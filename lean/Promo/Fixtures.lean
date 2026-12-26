import Promo.Syntax
import Promo.Semantics
import Promo.Evaluator

namespace Promo.Fixtures

set_option maxRecDepth 8192

/-!
# Promo Unary Program Fixtures

Compact, pure six-symbol Promo v2 programs for:
- `factorial` (79 symbols): `n ↦ n!` for `n ≥ 0` (`0! = 1`)
- `collatz` (91 symbols): `n ↦` Collatz stopping time to reach `1` (`collatz 0 = 0`, `collatz 1 = 0`)
- `prime` (150 symbols): `n ↦ 1` if `n` is prime else `0` (`n ≥ 0`)

The exact same six-symbol strings are checked in at `fixtures/{factorial,collatz,prime}.promo`.
Every sample evaluation theorem below is kernel-verified via `runSmallStep_sound`
using only standard Lean axioms.
-/

/-- 79-symbol Promo v2 program computing `n ↦ n!` (`n ≥ 0`). -/
def factorialSource : String :=
  "><>+<##>#<+--<+>#+--<+>>+<#@+-->#@#<#@>#<<#@@>>>#<<##+-->>>#@>#<<<<#@@+-->+<#@#"

/-- 91-symbol Promo v2 program computing the Collatz stopping time of `n` (`0, 1 ↦ 0`). -/
def collatzSource : String :=
  "><#@>>#<#<+--<+>#+--#@#+--<+>##@+--<++++++>#@@+-+>>+<<##<###>>#<#@+-<->->+<##+-->>#@@<++++<"

/-- 150-symbol Promo v2 program deciding primality (`n ↦ 1` if `n` is prime else `0`). -/
def primeSource : String :=
  "><#@##+--<+>#+-->+<#@+--##+--<+>>>>+<<###>>#@@@<<->+<<#@@+->#<-<<#@>#@@>#@#+--<+>>+<##@+->>-<<+--<#>+-##<<->>+-##@<+>>#@+#@#<<##>>>-<<+>>#@@#<<+--#@#@"

theorem factorial_len : progLen factorialSource = 79 := by decide
theorem collatz_len   : progLen collatzSource = 91 := by decide
theorem prime_len     : progLen primeSource = 150 := by decide

/-- Helper for certifying a fixture evaluation via `runSmallStep_sound`. -/
private theorem certEval {src : String} {inp out : Int} {limit steps : Nat} {finalHead : Int}
    (h : runSmallStep (decode src) inp limit = .halted out steps finalHead) :
    HaltsWith src inp out :=
  runSmallStep_sound h

/-! ## Kernel-verified sample evaluations: `factorial` -/

theorem factorial_0 : HaltsWith factorialSource 0 1 :=
  certEval (limit := 20) (steps := 13) (finalHead := 0) (by decide)

theorem factorial_1 : HaltsWith factorialSource 1 1 :=
  certEval (limit := 50) (steps := 40) (finalHead := 0) (by decide)

theorem factorial_2 : HaltsWith factorialSource 2 2 :=
  certEval (limit := 150) (steps := 120) (finalHead := 0) (by decide)

theorem factorial_3 : HaltsWith factorialSource 3 6 :=
  certEval (limit := 350) (steps := 329) (finalHead := 0) (by decide)

theorem factorial_4 : HaltsWith factorialSource 4 24 :=
  certEval (limit := 1100) (steps := 1055) (finalHead := 0) (by decide)

/-! ## Kernel-verified sample evaluations: `collatz` -/

theorem collatz_0 : HaltsWith collatzSource 0 0 :=
  certEval (limit := 15) (steps := 8) (finalHead := 0) (by decide)

theorem collatz_1 : HaltsWith collatzSource 1 0 :=
  certEval (limit := 15) (steps := 10) (finalHead := 0) (by decide)

theorem collatz_2 : HaltsWith collatzSource 2 1 :=
  certEval (limit := 60) (steps := 54) (finalHead := 0) (by decide)

theorem collatz_3 : HaltsWith collatzSource 3 7 :=
  certEval (limit := 700) (steps := 651) (finalHead := 0) (by decide)

theorem collatz_4 : HaltsWith collatzSource 4 2 :=
  certEval (limit := 150) (steps := 116) (finalHead := 0) (by decide)

theorem collatz_5 : HaltsWith collatzSource 5 5 :=
  certEval (limit := 500) (steps := 471) (finalHead := 0) (by decide)

theorem collatz_6 : HaltsWith collatzSource 6 8 :=
  certEval (limit := 800) (steps := 731) (finalHead := 0) (by decide)

/-! ## Kernel-verified sample evaluations: `prime` -/

theorem prime_0 : HaltsWith primeSource 0 0 :=
  certEval (limit := 10) (steps := 2) (finalHead := 0) (by decide)

theorem prime_1 : HaltsWith primeSource 1 0 :=
  certEval (limit := 10) (steps := 4) (finalHead := 0) (by decide)

theorem prime_2 : HaltsWith primeSource 2 1 :=
  certEval (limit := 150) (steps := 128) (finalHead := 0) (by decide)

theorem prime_3 : HaltsWith primeSource 3 1 :=
  certEval (limit := 350) (steps := 305) (finalHead := 0) (by decide)

theorem prime_4 : HaltsWith primeSource 4 0 :=
  certEval (limit := 450) (steps := 403) (finalHead := 0) (by decide)

theorem prime_5 : HaltsWith primeSource 5 1 :=
  certEval (limit := 950) (steps := 880) (finalHead := 0) (by decide)

theorem prime_6 : HaltsWith primeSource 6 0 :=
  certEval (limit := 900) (steps := 820) (finalHead := 0) (by decide)

theorem prime_7 : HaltsWith primeSource 7 1 :=
  certEval (limit := 1800) (steps := 1750) (finalHead := 0) (by decide)

theorem prime_9 : HaltsWith primeSource 9 0 :=
  certEval (limit := 2300) (steps := 2240) (finalHead := 0) (by decide)

end Promo.Fixtures
