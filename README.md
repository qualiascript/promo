# Promo (v2)

**Promo** (Procedural Model), originally designed by **qualiascript**, is a six-symbol programming language in which every finite word over `+-<>#@` is a valid program. Unlike Brainfuck, which requires balanced loop brackets, Promo uses conditional procedure calls for repetition and repurposes `+-` and `-+` as dual procedure separators that allocate integer-indexed procedure slots (`0, 1, -1, 2, -2, …`). Empty procedures are valid, calls to missing procedures are silently skipped, and `><` reads the next integer from the input stream into the current cell. Every one of the $6^n$ words of length $n$ is directly executable without syntax filtering or mode splitting—leaving halting as the only question.

Busy Beaver and Kolmogorov complexity ask dual questions over the same set of halting Promo programs evaluated with all inputs equal to `0` (empty input stream, so every `><` zeroes the current cell):

- **BB(*n*)**: the largest integer returned by a halting Promo program of exact length *n* (with all inputs `0`).
- **K(*z*)**: the shortest Promo length that halts with output *z* (with all inputs `0`).

A single halting length-*n* Promo program returning *z* simultaneously certifies **BB(*n*) ≥ *z*** and **K(*z*) ≤ *n***.

Programs share an unbounded integer tape across procedure calls and return the integer under the head upon halting.

The [certified Busy Beaver records](bounds/README.md) reach **BB(15) ≥ 1,092**, **BB(16) ≥ 265,716**, and **BB(17) ≥ 3⁵²**. By length 18 a program already outputs more than a million decimal digits ($2^{2^{512}-1}$); at length 20 a certified program exceeds $2 \uparrow\uparrow 8$; and Promo v2's negative procedures and threefold static branching push length 21 past $2 \uparrow\uparrow 16{,}379$ and length 22 past $2 \uparrow\uparrow (2^{2^{65536}}+2)$—both strictly proved larger than the Promo v1 records in Lean 4.

- [Language specification and evaluator optimizations](PROMO.md)
- [Constructive proof of Turing completeness](UNIVERSALITY.md)
- [Busy Beaver and Kolmogorov complexity bounds](bounds/README.md)
- [Lean 4 formalization and machine-checked proofs](lean/)

## Running Promo programs

### Python optimizing evaluator

Requires Python 3.10 or later. [promo.py](promo.py) reads Promo source from a file or standard input. Pass `--input N` (repeatable for multiple `><` reads; defaults to `0` once exhausted). The following example doubles 7 and prints 14:

```sh
echo '><#+--#++' | python3 promo.py --input 7
```

Pass `--limit N` to cap optimized instruction dispatches and `--stats` to print the dispatch count. Run the Python test suite with `python3 -m unittest -v`. The register-machine compiler in [register_translation.py](register_translation.py) produces standard six-symbol Promo v2 source for the universality proof.

### Lean 4 formalization, Turing completeness, and verified bounds

The [lean/](lean/) directory provides a self-contained Lean 4 formalization of Promo v2 with no external dependencies, zero `sorry`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **[Promo/Syntax.lean](lean/Promo/Syntax.lean)** — Alphabet filtering, greedy `+-`/`-+` integer-slot splitting (`0 → +1, -1, +2, -2, …`), `><` input tokenization, and static/dynamic call parsing.
- **[Promo/Semantics.lean](lean/Promo/Semantics.lean)** — Exact small-step operational semantics (`step`, `StepN`, `Steps`, `HaltsWithStream`, `HaltsWith`, `HaltsZero`, `Diverges`, `BBGe`, `KLe`).
- **[Promo/Shortcuts.lean](lean/Promo/Shortcuts.lean)** — Verified algebraic lemmas for repeated moves and adds, `><` input steps, signed static/dynamic calls, linear multiplier procedures, and exponential affine iteration (`iterAffine`).
- **[Promo/Evaluator.lean](lean/Promo/Evaluator.lean)** & **[Main.lean](lean/Main.lean)** — Executable sparse-tape evaluator, its soundness proof (`runSmallStepStream_sound`), and the `promo-lean` CLI (accepting repeatable `--input N`).
- **[Promo/Bounds.lean](lean/Promo/Bounds.lean)** — Machine-checked exact halting witnesses for all 23 rows (`n = 0..22`) of [bounds/busy-beaver.tsv](bounds/busy-beaver.tsv), built on [SmallRecords.lean](lean/Promo/SmallRecords.lean), [Selector.lean](lean/Promo/Selector.lean), [Cascade.lean](lean/Promo/Cascade.lean), [Towers.lean](lean/Promo/Towers.lean), [Hyper.lean](lean/Promo/Hyper.lean), [HyperGrowth.lean](lean/Promo/HyperGrowth.lean), and [ThreeMode.lean](lean/Promo/ThreeMode.lean).
- **[Promo/Towers.lean](lean/Promo/Towers.lean)**, **[Promo/HyperGrowth.lean](lean/Promo/HyperGrowth.lean)**, & **[Promo/ThreeMode.lean](lean/Promo/ThreeMode.lean)** — Symbolic lower-bound proofs for the largest outputs, including $\mathrm{BB}(n) \ge 10^{1\,000\,000}$ for all $n \ge 18$, $2 \uparrow\uparrow 8$ at length 20, $2 \uparrow\uparrow 16{,}379$ at length 21, and $2 \uparrow\uparrow (2^{2^{65536}}+2)$ at length 22, plus strict dominance proofs over the v1 length-21 and length-22 records.
- **[Promo/Kolmogorov.lean](lean/Promo/Kolmogorov.lean)** — Machine-checked description-length bounds (`K(z) ≤ n`) for all Busy Beaver witnesses, a verified balanced-Horner encoder for all `z ∈ ℕ`, and the uniform bounds **`K(z) ≤ 26` for `0 ≤ z ≤ 10,000`** and **`K(z) ≤ 29` for every `0 ≤ z ≤ 65,535`**; [bounds/kolmogorov.tsv](bounds/kolmogorov.tsv) lists a verified witness for all 65,536 integers in `0..65,535`.
- **[Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean)** — Shepherdson–Sturgis register machines (`RMProg`), the six-symbol Promo v2 compiler (`translate`, mirroring `JNZ` helpers into negative slots via `-+`) matching [register_translation.py](register_translation.py), the signed-integer wrapper (`translateSigned`) over the canonical `ℤ ↔ ℕ` bijection, and halting/divergence equivalences (`translate_halts_iff`, `translate_diverges_iff`, `translateSigned_halts_iff`, `translateSigned_diverges_iff`).
- **[Promo/Partrec.lean](lean/Promo/Partrec.lean)** — Kleene partial recursive functions (`PartrecCode`, `PartrecEval`) compiled to register machines and then six-symbol Promo v2, proving Turing completeness over both `ℕ` (`promo_turing_complete_nat`) and signed `ℤ` (`promo_turing_complete_int`).
- **[Promo/Fixtures.lean](lean/Promo/Fixtures.lean)** — Kernel-verified sample evaluations for the unary Promo programs in [fixtures/](fixtures/).

Build and run the Lean 4 project:

```sh
cd lean && lake build
echo '><#+--#++' | ./.lake/build/bin/promo-lean --input 7
```

## Example fixtures

The [fixtures/](fixtures/) directory contains three pure six-symbol unary Promo programs. Each reads its input via a leading `><` and leaves a clean tape (only the output cell nonzero, if any) with the head returned to cell `0`:

- **[fixtures/factorial.promo](fixtures/factorial.promo)** (79 symbols) — computes *n*! for *n* ≥ 0 (`0! = 1`).
- **[fixtures/collatz.promo](fixtures/collatz.promo)** (91 symbols) — computes the Collatz stopping time to reach 1 (`0, 1 ↦ 0`; `27 ↦ 111`).
- **[fixtures/prime.promo](fixtures/prime.promo)** (150 symbols) — returns `1` if *n* is prime and `0` otherwise (*n* ≥ 0).

```sh
python3 promo.py fixtures/factorial.promo --input 6      # 720
python3 promo.py fixtures/collatz.promo --input 27       # 111
python3 promo.py fixtures/prime.promo --input 29         # 1
```

Promo is distributed under the [GNU General Public License](LICENSE).
