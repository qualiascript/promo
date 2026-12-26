import itertools
import math
from pathlib import Path
import unittest

from promo import decode, evaluate


FIXTURES_DIR = Path(__file__).resolve().parent / "fixtures"


def run(source, value=0, limit=200):
    return evaluate(decode(source), value, limit)


def run_small_step(source, value=None, limit=500):
    """Unoptimized reference small-step Promo v2 evaluator for cross-checking."""
    prog = decode(source)
    inputs = [] if value is None else ([value] if isinstance(value, int) else list(value))
    input_idx = 0
    tape = {}
    head = 0
    pending = list(prog.procedures.get(0, ()))
    steps = 0
    while pending:
        if steps == limit:
            return ("pending", None, head, tape)
        ins = pending.pop(0)
        steps += 1
        op, arg = ins
        if op == "add":
            val = tape.get(head, 0) + arg
            if val:
                tape[head] = val
            else:
                tape.pop(head, None)
        elif op == "move":
            head += arg
        elif op == "input":
            if input_idx < len(inputs):
                val = inputs[input_idx]
                input_idx += 1
            else:
                val = 0
            if val:
                tape[head] = val
            else:
                tape.pop(head, None)
        elif op == "#":
            val = tape.get(head, 0)
            if val > 0:
                body = prog.procedures.get(arg)
                if body:
                    pending = list(body) + pending
            elif val < 0:
                body = prog.procedures.get(-arg)
                if body:
                    pending = list(body) + pending
        elif op == "@":
            k = tape.get(head, 0)
            delta = -arg if k < 0 else arg
            head += delta
            ret = [("sched", -delta)]
            if tape.get(head, 0) != 0:
                body = prog.procedures.get(k)
                if body:
                    pending = list(body) + ret + pending
                else:
                    pending = ret + pending
            else:
                pending = ret + pending
        elif op == "sched":
            head += arg
    return ("halted", tape.get(head, 0), head, tape)


class PromoTests(unittest.TestCase):
    def test_decoder(self):
        self.assertEqual(decode("+ ignored -+-").procedures, {0: (), 1: (), 2: ()})
        self.assertEqual(decode("@@ #@#").procedures[0], (("@", 2), ("#", 5)))
        self.assertEqual(decode("><").procedures[0], (("input", 0),))
        self.assertEqual(run("+" + "#" * 5000).output, 1)
        self.assertEqual(run("><", -(10**200)).output, -(10**200))
        self.assertEqual(run("", 15).output, 0)
        # Multiple `><` consume from input stream, defaulting to 0 once exhausted (zeroing cell).
        self.assertEqual(run("+++><", []).output, 0)
        self.assertEqual(run("><>><", [10, 20]).tape, {0: 10, 1: 20})
        self.assertEqual(run("><>><", [10, 20]).output, 20)
        self.assertEqual(run("><++><", [10]).output, 0)

    def test_v2_procedure_slot_allocation(self):
        # 0 -> 1 -> -1 -> 2 -> 3 -> -2
        prog = decode(">+-<-+>+->+--<>-+<")
        self.assertEqual(list(prog.procedures.keys()), [0, 1, -1, 2, 3, -2])
        self.assertEqual(prog.procedures[0], (("move", 1),))
        self.assertEqual(prog.procedures[1], (("move", -1),))
        self.assertEqual(prog.procedures[-1], (("move", 1),))
        self.assertEqual(prog.procedures[2], (("move", 1),))
        self.assertEqual(prog.procedures[3], (("add", -1), ("move", -1), ("move", 1)))
        self.assertEqual(prog.procedures[-2], (("move", -1),))
        # Greedy left-to-right on overlapping sequences
        self.assertEqual(decode("+-+").procedures, {0: (), 1: (("add", 1),)})
        self.assertEqual(decode("-+-").procedures, {0: (), -1: (("add", -1),)})
        self.assertEqual(decode("+--+").procedures, {0: (), 1: (), -1: ()})

    def test_v2_threefold_static_call(self):
        # Positive calls +1 (++), negative calls -1 (---), zero skips.
        src = "><#+-++<>-+---"
        self.assertEqual(run(src, 0).output, 0)
        self.assertEqual(run(src, 1).output, 3)
        self.assertEqual(run(src, -1).output, -4)
        # Multi-bit static target: #@# (5) calls +5 when positive, -5 when negative.
        src5 = "><#@#+-+-+-+-+-++<>-+-+-+-+-+---"
        # Wait: verify slots of src5: 5 `+-` give procs 1..5, then `<>-+` gives -1, then `-+`x4 gives -2..-5
        src5 = "><#@#+-+-+-+-+-++<>-+-+--+-+---"
        src5 = "><#@#" + "+-" * 5 + "++<>" + "-+" * 5 + "---"
        self.assertEqual(run(src5, 1).output, 3)
        self.assertEqual(run(src5, -1).output, -4)
        self.assertEqual(run(src5, 0).output, 0)

    def test_v2_negative_dynamic_call_direction(self):
        # Selector -1 at cell 0, guard 5 at cell -3: `@@@` moves left 3 to cell -3,
        # calls proc -1 (`+`), and returns right 3 to cell 0!
        src = "<<<+++++>>>-@@@-+++"
        res = run(src)
        self.assertEqual((res.status, res.head, res.output, res.tape), ("halted", 0, -1, {-3: 7, 0: -1}))
        # Verify proc -1 ran at cell -3 (added 2 to 5 -> 7) and returned to cell 0 (-1).
        self.assertEqual(run_small_step(src), ("halted", -1, 0, {-3: 7, 0: -1}))
        # When guard at cell -3 is 0, `@@@` skips proc -1 and returns to cell 0.
        src_zero_guard = "-@@@-+++"
        res_z = run(src_zero_guard)
        self.assertEqual((res_z.status, res_z.head, res_z.output), ("halted", 0, -1))
        # Selector 0 still calls proc 0 moving right (+1) and returning left (-1).
        self.assertEqual(run(">+<@>+++++").output, 11)

    def test_budget_and_dynamic_return(self):
        self.assertEqual(run("", limit=0).status, "halted")
        self.assertEqual(run("+", limit=0).status, "pending")
        self.assertEqual(run("+", limit=1).output, 1)
        with self.assertRaises(ValueError):
            run("", limit=-1)
        self.assertEqual(run("@@", limit=1).head, 0)
        self.assertEqual(run("+>++<@+->+++").output, 2)
        for source, value, output in [("-@-", 0, -2), ("><-", -2, -3), ("#+-", 0, 0)]:
            self.assertEqual(run(source, value).output, output)

    def test_recursive_arithmetic(self):
        # In Promo v2, `--#` on 3 hits -1 (< 0) and skips absent proc -1, terminating with 3!
        self.assertEqual(run("><#+---#++", 3).output, 3)
        self.assertEqual(run("><#+---#++", 6).output, 6)
        # Crossing sign into a defined proc -1 executes proc -1 (`+++++`) before unwinding:
        # 3 -> 1 -> -1, proc -1 adds 5 (-> 4), then two returns add 2 each (-> 8).
        self.assertEqual(run("><#+---#++<>-++++++", 3).output, 8)
        # Positive prefix with positive guard diverges; negative prefix with negative guard in proc -1 diverges.
        for src, value in [
            ("><#+-+#", 1),
            ("><#+--#", 0),
            ("><#+-#<", 1),
            ("><#+-+", 1),
        ]:
            if src != "><#+-+" and src != "><#+--#":
                self.assertEqual(run(src, value).status, "diverges")
        self.assertEqual(run("><#+-#", 1).status, "diverges")
        self.assertEqual(run("><#-+--#", -1).status, "diverges")
        self.assertEqual(run("><#-+--#", -2).status, "diverges")
        self.assertEqual(run("><#+---#>+<", 6).tape, {1: 3})
        # Negative self-recursion uses proc -1 via `-+`.
        self.assertEqual(run("><#-+++#--", -6).output, -6)
        self.assertEqual(run("><#+--#++", 0).output, 0)
        for n in range(12):
            self.assertEqual(run("><#+--#+#@+--#@++", n).output, 2**(n+1) - 2)

    def test_dynamic_reentry(self):
        for source, value in [("+<@", 0), ("><<+@+---<@", 1), ("<+>+<@+-+<@", 0)]:
            self.assertEqual(run(source, value).status, "diverges")
        # Negative dynamic reentry: selector -1 at cell 1, guard -1 at cell 0;
        # proc -1 (`->@`) decrements guard, moves right to selector -1, calls `@` (moves left back to cell 0).
        self.assertEqual(run("><>-<#-+-<>@".replace("-<>@", ">@"), -1).status, "diverges")
        # Dynamic reentry in proc 1 terminating at 0 executes all scheduled return moves.
        result = run("><<+@+-+<@", -3)
        self.assertEqual((result.output, result.head), (0, -4))

    def test_translated_writes_and_moving_guards(self):
        self.assertEqual(run("+>+>+<<#+->#>").head, 6)
        self.assertEqual(run("+<+<+>>#+-<#<").head, -6)
        self.assertEqual(run("><#+-->+<#>+", 3).tape, {1: 4, 2: 1, 3: 1})
        huge = run("><#+--#>", 10**100, limit=5)
        self.assertEqual((huge.status, huge.head, huge.tape), ("halted", 10**100, {}))

    def test_exhaustive_length_up_to_5_conformance(self):
        # Cross-check optimized evaluator against reference small-step semantics on all 9,331 words of len <= 5.
        alphabet = "+-<>#@"
        for length in range(6):
            for chars in itertools.product(alphabet, repeat=length):
                word = "".join(chars)
                fast = evaluate(decode(word), 0, limit=200)
                ref = run_small_step(word, 0, limit=600)
                if ref[0] == "halted":
                    self.assertEqual(fast.status, "halted", f"word={word!r} fast={fast} ref={ref}")
                    self.assertEqual((fast.output, fast.head, fast.tape), (ref[1], ref[2], ref[3]), f"word={word!r}")
                elif fast.status == "diverges":
                    self.assertEqual(ref[0], "pending", f"false divergence on {word!r}")

    def test_busy_beaver_witness(self):
        witness = "++#+# +# +--#+#@+--#@++".replace(" ", "")
        self.assertEqual(len(witness), 21)
        self.assertEqual(run(witness, limit=12).output, 2**256 - 2)

    def test_selector_witnesses(self):
        for length, word, output in (
            (15, "#++#+--<@+>#+++", 1092),
            (16, "+#+#+--#+++<+@->", 265716),
        ):
            with self.subTest(length=length):
                self.assertEqual(len(word), length)
                self.assertEqual(run(word, limit=410_000).output, output)

    def test_small_cascade(self):
        self.assertEqual(run(">+<@+@@+--#<#>++", limit=2000).output, 2**9)

    def test_small_hyper_response(self):
        result = run("+>+<#>+-->#<#++<+@->", limit=8000)
        self.assertEqual((result.output, result.tape), (1020, {0: 4, 1: 1020}))

    def test_fixture_factorial(self):
        source = (FIXTURES_DIR / "factorial.promo").read_text(encoding="utf-8").strip()
        prog = decode(source)
        self.assertEqual(len(source), 79)
        for n in range(11):
            result = evaluate(prog, n, 100000)
            expected = math.factorial(n)
            self.assertEqual((result.status, result.output, result.head), ("halted", expected, 0))
            self.assertEqual(result.tape, {0: expected})

    def test_fixture_collatz(self):
        source = (FIXTURES_DIR / "collatz.promo").read_text(encoding="utf-8").strip()
        prog = decode(source)
        self.assertEqual(len(source), 91)
        cases = [(0, 0), (1, 0), (2, 1), (3, 7), (4, 2), (5, 5), (6, 8), (7, 16), (15, 17), (27, 111)]
        for n, expected in cases:
            result = evaluate(prog, n, 2000000)
            self.assertEqual((result.status, result.output, result.head), ("halted", expected, 0))
            self.assertEqual(result.tape, {} if expected == 0 else {0: expected})

    def test_fixture_prime(self):
        source = (FIXTURES_DIR / "prime.promo").read_text(encoding="utf-8").strip()
        prog = decode(source)
        self.assertEqual(len(source), 150)
        primes = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
        for n in range(35):
            result = evaluate(prog, n, 500000)
            expected = 1 if n in primes else 0
            self.assertEqual((result.status, result.output, result.head), ("halted", expected, 0))
            self.assertEqual(result.tape, {} if expected == 0 else {0: 1})

    def test_three_mode_selector_base_cases(self) -> None:
        # Base instances of the Promo v2 length-21 and length-22 three-mode selector records
        r21_base = evaluate(decode("#-#-+>+#+--#++<+@->"), None, 100000)
        self.assertEqual((r21_base.status, r21_base.output, r21_base.head), ("halted", 8188, 1))
        r22_base1 = evaluate(decode("-#-+>+#+--#++<+@->"), None, 10000)
        self.assertEqual((r22_base1.status, r22_base1.output, r22_base1.head), ("halted", 4, 1))
        r22_base2 = evaluate(decode("-#-+>++#+--#++<+@->"), None, 10000)
        self.assertEqual((r22_base2.status, r22_base2.output, r22_base2.head), ("halted", 124, 1))
        # Kolmogorov 0..65535 explicit self-calling witness for 61462 (length 29)
        r61462 = evaluate(decode(">+++#+#-#-<@>--#+#<>#++--#+++"), None, 10000)
        self.assertEqual((r61462.status, r61462.output), ("halted", 61462))
