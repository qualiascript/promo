# Promo v2 Is Turing Complete

**Original construction and proof by qualiascript; adapted to Promo v2 and mechanized in Lean 4 in [Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean) and [Promo/Partrec.lean](lean/Promo/Partrec.lean), with an executable Python compiler in [register_translation.py](register_translation.py).**

For every partial computable function *f* : ℤ ⇀ ℤ, there is a six-symbol Promo v2 word that, given single-integer input stream `[x]`, halts with output *f*(*x*) whenever *x* ∈ dom(*f*) and diverges otherwise. Conversely, every Promo v2 word computes a partial computable function. The construction uses only the [small-step v2 transition rules](PROMO.md#operational-semantics).

## Source register machine

We start from the register machines of [Shepherdson and Sturgis, *Computability of Recursive Functions* (1963), §§2, 4 and Theorem 10.3](https://www.cs.cmu.edu/~15455/resources/ShepherdsonSturgis1963.pdf#page=23). Theorem 10.3 provides a register program for every unary partial computable function on ℕ using finitely many natural-number registers (in fact three suffice), with the input initially in *R*₁, all other registers zero, and the output left in *R*₁ on halt.

We normalize the instruction set to four forms over a finite labelled table with a designated entry label and a distinguished halt destination `H`:

- `INC(r, j)` — increment *R*ᵣ and jump to *j*.
- `DEC(r, j)` — decrement *R*ᵣ (under the standard positive-register precondition) and jump to *j*.
- `JUMP(j)` — jump unconditionally to *j*.
- `JNZ(r, y, z)` — jump to *y* if *R*ᵣ ≠ 0, or to *z* if *R*ᵣ = 0.

Making both branches of a test explicit (swapping them to convert zero-tests into nonzero-tests), replacing fall-throughs with explicit next labels, and adding `JUMP`/`H` all reduce to an effective relabelling of the Shepherdson–Sturgis machine.

## Compiling to a six-symbol Promo v2 word

Lay out the tape with the program counter at address `−2`, a constant guard `1` at address `−1`, and register *R*ᵣ at address *r* − 1.

- **Procedure `0`** initializes the machine (and reads the input via a leading `><`).
- **Procedure `1`** is the instruction dispatcher.
- The *m* instruction labels receive consecutive positive procedure numbers `2, …, m + 1`, denoted *p*(*i*), with *p*(`H`) = 0.
- Each `JNZ` instruction receives a helper procedure at positive slot `h = m + 2 + k` **and an identical mirrored helper at negative slot `−h`** (padded with empty negative slots `−1, …, −(m + 1)` via `-+`). Because Promo v2's static call `B(h)` dispatches to `+h` on positive cells and `−h` on negative cells, mirroring each `JNZ` helper into `−h` makes `JNZ` test *R*ᵣ ≠ 0 uniformly on **both positive and negative** register values!

Write `U(d)` for *d* copies of `+` when *d* ≥ 0 and |*d*| copies of `-` when *d* < 0, and `B(k)` for the binary representation of *k* ≥ 1 with `1` written `#` and `0` written `@`. Exponents denote symbol repetition and juxtaposition denotes concatenation.

- **Procedure `0`:** `><` `<+<` `U(p(entry))` `#>>`. The leading `><` pops the input integer into cell `0`; `<+<` sets the guard at `−1` to `1` and moves to the counter at `−2`; `U(p(entry))` installs the initial nonnegative label; `#` starts the dispatcher if the counter is positive; and `>>` moves back to *R*₁ (`0`) once dispatch finishes.
- **Procedure `1`:** `@#`. From `−2`, `@` reads the nonnegative counter *p*(*i*), moves right `+1` to the guard `1` at `−1`, enters procedure *p*(*i*), and schedules a return move left `−1` to `−2`. The trailing `#` tail-calls procedure `1` whenever the updated counter is positive.
- **Instruction bodies:** Each begins and ends at `−1`. Define `Set(i, j)` = `<` `U(p(j) − p(i))` `>`, which updates the counter at `−2` from *p*(*i*) to *p*(*j*) and returns to `−1`.

| Instruction at *i* | Emitted body |
| --- | --- |
| `INC(r, j)` | `>`ʳ `+` `<`ʳ `Set(i, j)` |
| `DEC(r, j)` | `>`ʳ `-` `<`ʳ `Set(i, j)` |
| `JUMP(j)` | `Set(i, j)` |
| `JNZ(r, y, z)` (with helper *h*) | `Set(i, z)` `>`ʳ `B(h)` `<`ʳ |
| Helpers `+*h*` and `−*h*` for that `JNZ` | `<`ʳ⁺¹ `U(p(y) − p(z))` `>`ʳ⁺¹ |

`JNZ` first installs the zero-branch target *p*(*z*), then moves to *R*ᵣ and invokes `B(h)`. If *R*ᵣ > 0, `B(h)` calls `+h`; if *R*ᵣ < 0, `B(h)` calls `−h` (which has the exact same body); if *R*ᵣ = 0, `B(h)` skips. From *R*ᵣ, *r* + 1 left moves reach `−2`, where helper `±h` adds *p*(*y*) − *p*(*z*) to install *p*(*y*) and returns to *R*ᵣ. Every register—including *R*ᵣ—is preserved, and the cases *y* = `H`, *z* = `H`, and *y* = *z* all work uniformly.

Join all nonnegative bodies (`0, 1, 2, …, m + 1` and the positive `JNZ` helpers) with `+-`. When the program has at least one `JNZ` helper, append `m + 1` empty negative slots and the mirrored negative helpers using `-+`. Within every body, every arithmetic run is bracketed by `<`/`>` moves (and the only `><` is the intentional input instruction at the start of procedure `0`), so no unintended `+-`, `-+`, `><`, or merged call token can arise. Because every exponent and procedure index is computed from the finite instruction table, the translation is effective (implemented in [register_translation.py](register_translation.py) and proved decoder-exact in [Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean)).

**Example.** A one-instruction machine that increments *R*₁ and halts (no `JNZ` helpers needed) compiles to:

```text
><<+<++#>>+-@#+->+<<-->
```

On input `7`, `><` writes `7` to cell `0`, procedure `2` increments cell `0` to `8`, updates the counter from `2` to `0`, and returns to `−1`; the scheduled left move reaches the zero counter, ending dispatch, and procedure `0` moves back to cell `0` with output `8`.

## Simulation lemma

At the start of each dispatcher activation for label *i*, the head is at `−2`, cell `−2` holds *p*(*i*) > 0, cell `−1` holds `1`, each cell *r* − 1 holds *R*ᵣ, the input stream is exhausted (`[]`), and the only pending work outside the dispatcher is procedure `0`'s final `>>`. Each recursive call to procedure `1` is in tail position.

Initialization establishes this invariant. Assuming it holds at *i*, `@` enters procedure *p*(*i*) at `−1`, which performs the exact register update and counter transition in finitely many steps (invoking at most one finite, nonrecursive helper `+h` or `−h`) and returns to `−1`. The scheduled left move restores head position `−2`. A live successor reestablishes the invariant for the next activation; halting (`p(H) = 0`) skips the tail call `#`, so procedure `0` finishes at *R*₁. An entry of `H` yields that output immediately.

By induction, every finite source trace is simulated step-for-step: halting runs return the exact output, and infinite source runs produce infinitely many nonempty dispatcher cycles and thus diverge. This establishes Turing completeness over ℕ—and choosing a universal register machine yields a single universal Promo v2 word.

## Native signed input and output

Let *e* : ℤ → ℕ be the zigzag bijection enumerating **0, +1, −1, +2, −2, …**: *e*(0) = 0, *e*(*k*) = 2*k* − 1, and *e*(−*k*) = 2*k* for *k* > 0. For any partial computable *f* : ℤ ⇀ ℤ, the conjugated function *g* = *e* ∘ *f* ∘ *e*⁻¹ : ℕ ⇀ ℕ is partial computable and admits a register machine as above. Two finite register routines (implemented in `translate_signed` in [register_translation.py](register_translation.py) and verified in [Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean)) adapt that core machine to Promo's signed integer interface using the same `INC`, `DEC`, and `JNZ` compilation rules (with mirrored `±h` helpers ensuring `JNZ` handles negative residuals directly):

- **Input encoder (`x ↦ e(x)`).** Keep a residual in *R*₁ (initially *x*) and reserve two fresh zero scratch registers *I* and *T*. Starting from *I* = 0 (candidate `0`), stop whenever the residual is zero; otherwise increment *I* and shift the residual by −*I* on odd rounds and +*I* on even rounds (using two alternating control paths for parity, transferring *I* units to *T* while adjusting the residual and then restoring *I* from *T*). After round *i*, the residual equals *x* − *e*⁻¹(*i*), so it vanishes after exactly *e*(*x*) rounds. Moving *I* into *R*₁ leaves *e*(*x*) in *R*₁ with both scratch registers zero and all core registers untouched. Input `0` enters the core directly.
- **Output decoder (`n ↦ e⁻¹(n)`).** When the core halts with *n* = *g*(*e*(*x*)) in *R*₁, subtract pairs of units from *R*₁ until zero while counting complete pairs in *I*. If *n* = 2*k*, subtract *k* from zero to form −*k*; if *n* = 2*k* + 1, consuming the lone final unit leaves zero, and adding 1 + *k* forms *k* + 1. Both paths terminate at *e*⁻¹(*n*) while keeping scratch registers outside the core's register range. If the core diverges, the output decoder is never reached.

## Converse

A standard Turing machine can store the finite decoded program (with integer-indexed procedure table), the signed head position, the finitely many nonzero tape cells, the finite input stream, and the finite pending instruction list, decoding the source and simulating each small-step transition by elementary integer arithmetic. It halts with the current cell when pending work becomes empty and continues otherwise. Hence Promo v2 computes **precisely** the partial computable functions on ℤ. ∎
