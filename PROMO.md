# Promo v2 Specification

Promo v2 assigns a well-defined meaning to every finite word over the six-symbol alphabet `+-<>#@`, with integer-indexed procedures (`ℤ`), dual procedure separators (`+-` and `-+`), threefold sign-sensitive static and dynamic calls, and an unconditional `><` input instruction (no xPromo/iPromo mode split). This document specifies how source text is decoded, how the small-step abstract machine executes it, and which algebraic shortcuts the optimizing evaluator in [promo.py](promo.py) applies. A halting program outputs the integer under its final head position.

## Decoding a program

1. **Filter the alphabet.** Discard every character outside `+-<>#@`, including whitespace and prose. Any symbol from `+-<>#@` inside a comment still counts as code.
2. **Split procedures into integer slots.** Scan the retained word greedily left to right for the two-symbol separators `+-` and `-+`. Execution starts in procedure `0` (so initially the used slot interval is `[0, 0]`).
   - `+-` allocates the rightmost unused slot whose left neighbor is used (`max_used + 1`: `1, 2, 3, …`).
   - `-+` allocates the leftmost unused slot whose right neighbor is used (`min_used - 1`: `−1, −2, −3, …`).
   - Example allocation sequence: `0 → 1 → −1 → 2 → 3 → −2` from separators `+-`, `-+`, `+-`, `+-`, `-+`.
   - Overlapping sequences scan greedily left to right: `+-+` splits at `+-` leaving `+` in procedure `1`; `-+-` splits at `-+` leaving `-` in procedure `−1`; `+--+` yields empty procedures `0`, `1`, and `−1`.
   - Empty segments are valid: the empty word yields one empty procedure `0`.
3. **Tokenize each body left to right.**
   - `><` (scanned greedily whenever `>` is immediately followed by `<`) is a single **input** instruction.
   - Each remaining `+`, `-`, `<`, and `>` is a single arithmetic or head-move instruction.
   - At `#`, consume the longest contiguous run of `#` and `@` starting with that `#`. Read the run in binary (`#` = 1, `@` = 0) to obtain a static procedure magnitude *k* ≥ 1.
   - At `@`, consume consecutive `@` characters only. Their count *n* ≥ 1 is the dynamic call offset.

For example, `@#@` decodes as a dynamic call of offset 1 followed by a static call of magnitude 2. Because non-alphabet characters are stripped before tokenization, `# #@` becomes `##@` (a single static call of magnitude 6); write `#<>#@` to separate two consecutive calls with a canceling pair of moves (noting that `><` is input, whereas `<>` is left-then-right). Similarly, a `-` immediately preceding a `+-` separator forms `-+` first; insert a no-op such as `@` (when cell `h + 1 = 0` and cell `h ≥ 0`) if a body must end with `-` right before `+-`.

Every decoding pass is deterministic and consumes at least one character per token, with the leading character(s) uniquely selecting the rule. Arbitrarily large procedure targets are syntactically valid.

## Operational semantics

The tape maps integer addresses to integer values. Initially the head is at address `0`, every cell holds `0`, and the machine carries a finite integer input stream (empty by default). Execution begins unconditionally with the instructions of procedure `0` pending in source order.

Each step pops and executes the next pending instruction. Entering a procedure prepends its body ahead of the caller's remaining instructions. All procedures share the same tape, head, and input stream.

| Instruction | Transition |
| --- | --- |
| `+` or `-` | Add `1` or subtract `1` at the current head position. |
| `>` or `<` | Move the head right (`+1`) or left (`−1`) by one cell. |
| `><` (input) | Pop the next integer *x* from the input stream (or `0` if the stream is exhausted) and write *x* to the current head cell (`tape[head] := x`). |
| Static call of magnitude *k* ≥ 1 | Inspect the current cell *v* = `tape[head]`: if *v* > 0 and procedure `+*k*` exists, prepend body `+*k*`; if *v* < 0 and procedure `−*k*` exists, prepend body `−*k*`; if *v* = 0 (or the target procedure is absent), do nothing. |
| Dynamic call of offset *n* ≥ 1 | Read selector *k* = `tape[head]` at the **original** cell. If *k* ≥ 0 (including *k* = 0), move right by `+*n*` and schedule a return move `−*n*`; if *k* < 0, move left by `−*n*` and schedule a return move `+*n*`. If the **new** cell is nonzero and procedure *k* exists, prepend body *k* ahead of the scheduled return move. |
| Scheduled move of delta *δ* ∈ {`+*n*`, `−*n*`} | Move the head by *δ* from the head position when this instruction runs. Always consumes one step, even after a skipped dynamic call. |

Procedure `0` is a valid dynamic target (moving right `+n`, just like positive selectors), and negative procedure indices `−1, −2, …` are valid dynamic targets (moving left `−n` and returning right `+n`). Out-of-range targets are treated as absent. Finishing a procedure body consumes no step. When the pending sequence becomes empty, the machine halts and returns the integer at the head. Every nonempty pending sequence has a unique successor; an infinite transition sequence diverges.

**Examples.**
- In `><#+--#++`, `><` writes the input integer *x* to cell `0`, and `#` enters procedure `1` (`-#++`) if *x* > 0, doubling *x*. With no input (all inputs `0`), `><` writes `0` and `#` skips.
- In `-++#+#+--#++`, procedure `−1` is `+#+#` and procedure `+1` is `-#++`. On `−k < 0`, `#` enters procedure `−1`, which counts up to `0` and calls procedure `+1` on each unwind, mapping `−k ↦ 2^{k+1} − 2`.
- In `<++>-@-++`, cell `−1` holds `2` and cell `0` holds `−1`. Executing `@` at cell `0` reads negative selector `−1`, moves **left** to cell `−1` (nonzero guard), calls procedure `−1` (`+`, raising cell `−1` to `3`), and returns **right** to cell `0`.

**Program size, Busy Beaver, and Kolmogorov complexity.** Length counts all retained symbols, including `+-`, `-+`, and `><`, giving all $6^n$ words of length $n$ in one unified space. For Busy Beaver and Kolmogorov complexity, all inputs are `0` (empty input stream, so `><` zeroes the current cell):
- **BB(*n*)** is the maximum output among all halting length-*n* Promo words evaluated with all inputs `0`.
- **K(*z*)** is the minimum length of a Promo word halting with output *z* when all inputs are `0`.
The empty word witnesses `BB(0) = K(0) = 0`.

## Using the Python evaluator

Run `python3 promo.py [file]` with Python 3.10 or later (omit `file` to read from standard input). Pass `--input N` zero or more times to supply the input stream (default empty, where every `><` writes `0`). The evaluator uses arbitrary-precision integers, a sparse tape, and explicit stacks.

| Outcome | CLI behavior |
| --- | --- |
| Halted | Prints the output integer to stdout and exits with status `0`. |
| Step budget exhausted | Prints `pending` to stderr and exits with status `1`. |
| Divergence proved by a shortcut rule | Prints `diverges` to stderr and exits with status `2`. |

`--limit N` caps the number of optimized evaluator dispatches, and `--stats` prints that dispatch count to stderr. Each dispatch executes one optimized instruction (which may collapse a straight-line block, scan a tape progression, or evaluate a closed-form affine loop). A `pending` result indicates only that the budget was reached.

From Python, pass `decode(source)` to `evaluate` in [promo.py](promo.py) (with `value` as an `int`, an iterable of `int`, or `None`); a halting `Result` exposes `output`, `head`, `steps`, and the sparse `tape`. The [universality proof](UNIVERSALITY.md) and the [Lean 4 formalization](lean/) are stated directly over the small-step semantics above.

## Fast-evaluator optimizations

### Straight-line blocks and calls

Between calls and `><` inputs, the head follows a fixed path and every write adds a constant. The compiler in [promo.py](promo.py) folds each straight-line run into a single block storing an exit displacement and a map from relative offsets to net increments; execution applies the increments and then shifts the head. Opposite increments cancel even across intermediate head moves. Static calls of magnitude *k* are dropped prior to block folding only when **both** procedures `+*k*` and `−*k*` are missing or empty, and skipped dynamic calls whose moves have no intervening writes are elided at runtime.

Procedure numbers remain fixed throughout compilation, and dynamic targets are resolved at runtime. Folding operates strictly on decoded instruction streams, so removing a dead call never merges adjacent source tokens.

### Collapsing self-recursive activations

Consider a procedure *p* ≠ 0 consisting of a straight-line prefix *P*, a static self-call `#` of magnitude |*p*|, and a suffix *S*. Each recursive activation executes *P* once. When the self-call first encounters a guard that no longer has the sign of *p* (either `0` or the opposite sign), pending work consists of one copy of *S* **per activation**, including the final one, preceded by a call to procedure `−*p*` if the exit guard crossed to the opposite sign and `−*p*` is defined.

If *P* has zero net head displacement, let *g* be the guard cell on entry (with the sign of *p*) and *d* its net increment in *P*:
- For *p* > 0: if *g* + *d* ≤ 0 then *k* = 1 (crossing sign iff *g* + *d* < 0); otherwise *d* ≥ 0 diverges, and *d* < 0 exits at *k* = ⌈*g*/(−*d*)⌉ (crossing sign iff (−*d*) ∤ *g*).
- For *p* < 0: symmetrically, if *g* + *d* ≥ 0 then *k* = 1 (crossing sign iff *g* + *d* > 0); otherwise *d* ≤ 0 diverges, and *d* > 0 exits at *k* = ⌈(−*g*)/*d*⌉ (crossing sign iff *d* ∤ *g*).

Unlike Promo v1, stepping past zero (e.g., `--#++` on `3`: `3 → 1 → −1`) terminates cleanly (calling procedure `−1` if defined, or skipping if absent) rather than diverging.

The evaluator applies *P*'s net increments multiplied by *k*, runs procedure `−*p*` if the sign crossed and `−*p*` exists, and otherwise handles *S*:
- A stationary additive suffix applies its increments multiplied by *k*.
- A pure-movement suffix displaces the head by *k* times its stride.
- A suffix that both moves and writes translates its writes on each return, and a suffix with nested calls replays in order unless the affine rule below applies.

### Three additional shortcuts

1. **Moving-head scans.** When *P* moves by a nonzero stride *s* with no net writes, successive guards lie at *h* + *s*, *h* + 2*s*, …. The evaluator scans this arithmetic progression to its first entry that does not match the sign of *p*—guaranteed to exist by finite tape support—jumps directly there, invokes `−*p*` if it landed on the opposite sign, and applies *S* the same number of times.
2. **Closed-form affine unwind.** A positive procedure that decrements by 1, recurses on itself, and adds *m* ≥ 0 computes multiplication by *m* on nonnegative inputs (with zero skipping the call). A suffix built from such calls and nonnegative scalar additions acts as *F*(*x*) = *ax* + *b* on nonnegative integers, so *k* unwinds evaluate *F*ᵏ(*x*) = *a*ᵏ*x* + *b*(1 + *a* + … + *a*ᵏ⁻¹) via fast integer exponentiation.
3. **Dynamic reentry detection.** When a procedure *p* begins with a straight-line block whose shift cancels the direction of its following dynamic call (`−n` for *p* ≥ 0, `+n` for *p* < 0), preserves the selector cell naming *p*, and sees a nonzero guard, every recursive entry begins at the same head. Only the block's fixed increment *d* at that head changes the guard; if the arithmetic progression never hits zero, divergence is proved immediately.

## Verification and conformance

- **Python test suite:** `python3 -m unittest -v` tests decoding, `+-`/`-+` integer slot allocation, threefold static calls, leftward negative dynamic calls, `><` input streams and zeroing, recursion shortcuts (including sign-crossing and negative self-recursion), dynamic reentry, the Busy Beaver witnesses, the `factorial`/`collatz`/`prime` fixtures, and the register-machine translation. The optimizing evaluator is also cross-checked against an independent small-step evaluator on all 9,331 words of length at most 5.
- **Lean 4 formalization:** [lean/](lean/) formalizes the exact Promo v2 small-step semantics, proves `runSmallStepStream_sound` for the executable `promo-lean` evaluator, and machine-checks the Busy Beaver bounds (including the new Promo v2 records at lengths 21 and 22), Kolmogorov bounds (`0..65,535`), sample fixture evaluations, and Turing completeness.
