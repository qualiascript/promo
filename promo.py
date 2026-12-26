"""Promo v2 optimizing compiler and evaluator."""

import argparse
from dataclasses import dataclass
from itertools import groupby
from pathlib import Path
import sys
from typing import Literal


Instruction = tuple[str, int]
Body = tuple[Instruction, ...]


@dataclass(frozen=True)
class Program:
    procedures: dict[int, Body]


def _parse_body(part: str) -> Body:
    body: list[Instruction] = []
    i = 0
    while i < len(part):
        symbol = part[i]
        start = i
        if symbol == ">" and i + 1 < len(part) and part[i + 1] == "<":
            body.append(("input", 0))
            i += 2
            continue
        i += 1
        if symbol == "#":
            while i < len(part) and part[i] in "#@":
                i += 1
            digits = part[start:i].replace("#", "1").replace("@", "0")
            body.append(("#", int(digits, 2)))
        elif symbol == "@":
            while i < len(part) and part[i] == "@":
                i += 1
            body.append(("@", i - start))
        elif symbol in "+-":
            body.append(("add", 1 if symbol == "+" else -1))
        else:
            body.append(("move", 1 if symbol == ">" else -1))
    return tuple(body)


def decode(source: str) -> Program:
    word = "".join(char for char in source if char in "+-<>#@")
    raw_parts: dict[int, str] = {}
    cur_id = 0
    max_id = 0
    min_id = 0
    buf: list[str] = []
    i = 0
    while i < len(word):
        if i + 1 < len(word) and word[i] == "+" and word[i + 1] == "-":
            raw_parts[cur_id] = "".join(buf)
            buf = []
            max_id += 1
            cur_id = max_id
            i += 2
        elif i + 1 < len(word) and word[i] == "-" and word[i + 1] == "+":
            raw_parts[cur_id] = "".join(buf)
            buf = []
            min_id -= 1
            cur_id = min_id
            i += 2
        else:
            buf.append(word[i])
            i += 1
    raw_parts[cur_id] = "".join(buf)
    procedures = {pid: _parse_body(part) for pid, part in raw_parts.items()}
    return Program(procedures)


@dataclass
class Result:
    status: Literal["halted", "pending", "diverges"]
    steps: int
    head: int
    tape: dict[int, int]

    @property
    def output(self) -> int | None:
        if self.status == "halted":
            return self.tape.get(self.head, 0)
        return None


def add(tape: dict[int, int], address: int, delta: int) -> None:
    value = tape.get(address, 0) + delta
    if value:
        tape[address] = value
    else:
        tape.pop(address, None)


@dataclass
class Block:
    """Net head movement and tape increments relative to the entry head."""
    shift: int
    writes: dict[int, int]

    def apply(self, tape: dict[int, int], head: int, count: int = 1) -> int:
        # A repeated moving block has translated writes. Only batch it if it has no writes.
        if count != 1 and self.shift and self.writes:
            raise ValueError("moving writes require individual iterations")
        for offset, delta in self.writes.items():
            add(tape, head + offset, count * delta)
        return head + count * self.shift


def fold(body: Body, procedures: dict[int, Body]) -> tuple:
    # A static call to k is dead only when both +k and -k are absent or empty.
    live = (
        ins for ins in body
        if ins[0] != "#" or procedures.get(ins[1]) or procedures.get(-ins[1])
    )
    folded = []
    for arithmetic, group in groupby(live, key=lambda ins: ins[0] in ("add", "move")):
        if not arithmetic:
            folded.extend(group)
            continue
        shift = 0
        writes: dict[int, int] = {}
        for op, delta in group:
            if op == "move":
                shift += delta
            else:
                add(writes, shift, delta)
        if writes or shift:
            folded.append(Block(shift, writes))
    return tuple(folded)


@dataclass
class Recursion:
    number: int
    prefix: Block
    suffix: tuple
    affine_suffix: tuple[int, int] | None = None

    def depth(self, tape: dict[int, int], head: int) -> tuple[int, bool] | None:
        """First positive iteration where the self-call does not reenter `self.number`.

        Returns `(count, crossed_sign)`, or `None` when the loop provably diverges.
        `crossed_sign` is True if the exit guard has opposite sign to `self.number`
        (so a call to `-self.number` must fire before unwinding `suffix`).
        """
        positive = self.number > 0
        stride = self.prefix.shift
        if stride:
            # The compiler only selects moving prefixes with no writes. A finite
            # tape support guarantees a zero somewhere on this arithmetic progression.
            count = 1
            while True:
                val = tape.get(head + count * stride, 0)
                if positive:
                    if val > 0:
                        count += 1
                        continue
                    return count, (val < 0)
                else:
                    if val < 0:
                        count += 1
                        continue
                    return count, (val > 0)
        guard = tape.get(head, 0)
        delta = self.prefix.writes.get(0, 0)
        g1 = guard + delta
        if positive:
            if g1 <= 0:
                return 1, (g1 < 0)
            if delta >= 0:
                return None
            step = -delta
            count = (guard + step - 1) // step
            g_end = guard + count * delta
            return count, (g_end < 0)
        else:
            if g1 >= 0:
                return 1, (g1 > 0)
            if delta <= 0:
                return None
            count = (-guard + delta - 1) // delta
            g_end = guard + count * delta
            return count, (g_end > 0)


def recursion_for(number: int, body: tuple) -> Recursion | None:
    if number == 0:
        return None
    pc = 0
    prefix = Block(0, {})
    if body and isinstance(body[0], Block):
        prefix = body[0]
        pc = 1
    if body[pc:pc + 1] != (("#", abs(number)),):
        return None
    if prefix.shift and prefix.writes:
        return None
    return Recursion(number, prefix, body[pc + 1:])


def scalar_delta(block: Block) -> int | None:
    if block.shift or any(offset != 0 for offset in block.writes):
        return None
    return block.writes.get(0, 0)


def multiplier(loop: Recursion) -> int | None:
    # A guarded positive call with x > 0 descends x times to 0 and adds m on each return.
    # On x == 0 the call is skipped, which also gives m*x.
    if loop.number <= 0:
        return None
    if scalar_delta(loop.prefix) != -1:
        return None
    if not loop.suffix:
        return 0
    if len(loop.suffix) == 1 and isinstance(loop.suffix[0], Block):
        return scalar_delta(loop.suffix[0])
    return None


def affine_suffix(body: tuple, multipliers: dict[int, int]) -> tuple[int, int] | None:
    """Compose nonnegative scalar additions and guarded positive multiplications."""
    a, b = 1, 0
    for ins in body:
        if isinstance(ins, Block):
            delta = scalar_delta(ins)
            if delta is None or delta < 0:
                return None
            b += delta
        elif ins[0] == "#" and ins[1] in multipliers:
            m = multipliers[ins[1]]
            a, b = a * m, b * m
        else:
            return None
    return a, b


def iterate_affine(x: int, a: int, b: int, count: int) -> int:
    if a == 0:
        return b
    if a == 1:
        return x + count * b
    if x == b == 0:
        return 0
    power = pow(a, count)
    return power * x + b * ((power - 1) // (a - 1))


@dataclass(frozen=True)
class DynamicReentry:
    offset: int
    procedure: int
    guard_delta: int


def mark_dynamic_reentry(number: int, body: tuple) -> tuple:
    if len(body) < 2 or not isinstance(body[0], Block) or isinstance(body[1], Block):
        return body
    prefix = body[0]
    op, offset = body[1]
    move_dir = -offset if number < 0 else offset
    # A recursive activation enters on the same head and leaves the selector intact.
    if op == "@" and prefix.shift == -move_dir and -move_dir not in prefix.writes:
        check = DynamicReentry(offset, number, prefix.writes.get(0, 0))
        return (prefix, check, *body[2:])
    return body


def plan(program: Program) -> dict[int, tuple]:
    bodies = {pid: fold(body, program.procedures) for pid, body in program.procedures.items()}
    loops: dict[int, Recursion] = {}
    multipliers: dict[int, int] = {}
    for pid, body in bodies.items():
        loop = recursion_for(pid, body)
        if loop is not None:
            loops[pid] = loop
            m = multiplier(loop)
            if m is not None and m >= 0:
                multipliers[pid] = m
    for pid, loop in loops.items():
        loop.affine_suffix = affine_suffix(loop.suffix, multipliers)
        bodies[pid] = (loop,)
    for pid, body in list(bodies.items()):
        bodies[pid] = mark_dynamic_reentry(pid, body)
    return bodies


def evaluate(
    program: Program,
    value: int | list[int] | tuple[int, ...] | None = None,
    limit: int | None = None,
) -> Result:
    """Run optimized instructions. Each dispatch consumes one unit of the fast budget.

    `value` may be an input stream (sequence of ints), a single int (treated as `[value]`),
    or `None` (empty stream, where every `><` writes `0`).
    """
    if limit is not None and limit < 0:
        raise ValueError("limit must be nonnegative")
    if value is None:
        inputs: list[int] = []
    elif isinstance(value, int):
        inputs = [value]
    else:
        inputs = list(value)
    input_idx = 0
    bodies = plan(program)
    tape: dict[int, int] = {}
    head = steps = 0
    # A frame may replay a suffix once per recursive activation, in return order.
    stack: list[tuple[tuple, int, int]] = [(bodies.get(0, ()), 0, 1)]
    while stack:
        body, pc, count = stack.pop()
        if not body:
            continue
        if steps == limit:
            return Result("pending", steps, head, tape)
        if pc + 1 < len(body):
            stack.append((body, pc + 1, count))
        elif count > 1:
            stack.append((body, 0, count - 1))
        steps += 1
        ins = body[pc]
        if isinstance(ins, Block):
            head = ins.apply(tape, head)
        elif isinstance(ins, Recursion):
            res = ins.depth(tape, head)
            if res is None:
                return Result("diverges", steps, head, tape)
            depth, crossed_sign = res
            head = ins.prefix.apply(tape, head, depth)
            opp_body = bodies.get(-ins.number) if crossed_sign else None
            if opp_body:
                if ins.suffix:
                    stack.append((ins.suffix, 0, depth))
                stack.append((opp_body, 0, 1))
                continue
            if not ins.suffix:
                continue
            cell = tape.get(head, 0)
            if ins.affine_suffix is not None and cell >= 0:
                result = iterate_affine(cell, *ins.affine_suffix, depth)
                add(tape, head, result - cell)
            elif len(ins.suffix) == 1 and isinstance(ins.suffix[0], Block):
                block = ins.suffix[0]
                if not block.shift or not block.writes:
                    head = block.apply(tape, head, depth)
                else:
                    stack.append((ins.suffix, 0, depth))
            else:
                stack.append((ins.suffix, 0, depth))
        else:
            if isinstance(ins, DynamicReentry):
                op, arg = "@", ins.offset
                move_dir = -arg if ins.procedure < 0 else arg
                guard = tape.get(head + move_dir, 0)
                if tape.get(head, 0) == ins.procedure and guard:
                    delta = ins.guard_delta
                    if delta == 0 or guard * delta > 0 or guard % delta:
                        return Result("diverges", steps, head, tape)
            else:
                op, arg = ins
            if op == "input":
                if input_idx < len(inputs):
                    val = inputs[input_idx]
                    input_idx += 1
                else:
                    val = 0
                if val:
                    tape[head] = val
                else:
                    tape.pop(head, None)
                continue
            if op == "@":
                target = tape.get(head, 0)
                delta = -arg if target < 0 else arg
                if not (bodies.get(target) and tape.get(head + delta, 0)):
                    continue
                head += delta
                stack.append(((Block(-delta, {}),), 0, 1))
            else:
                cell = tape.get(head, 0)
                if cell > 0:
                    target = arg
                elif cell < 0:
                    target = -arg
                else:
                    continue
                if not bodies.get(target):
                    continue
            stack.append((bodies[target], 0, 1))
    return Result("halted", steps, head, tape)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, help="read source from this file (default: stdin)")
    parser.add_argument("--input", action="append", type=int, help="input integer for >< (repeatable; defaults to 0)")
    parser.add_argument("--fast", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--limit", type=int, help="maximum evaluator steps")
    parser.add_argument("--stats", action="store_true", help="report step count on stderr")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 0:
        parser.error("--limit must be nonnegative")
    source = args.file.read_text(encoding="utf-8") if args.file else sys.stdin.read()
    result = evaluate(decode(source), args.input or [], args.limit)
    if args.stats:
        print(f"{result.steps} steps", file=sys.stderr)
    if result.status == "halted":
        print(result.output)
        return 0
    print(result.status, file=sys.stderr)
    return 1 if result.status == "pending" else 2


if __name__ == "__main__":
    # Decimal input and output are part of the model even for very large integers.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    raise SystemExit(main())
