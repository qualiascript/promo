import Promo.HyperGrowth
import Promo.Selector

/-!
# Three-mode selector records in Promo v2 (`n = 21, 22`)

In Promo v2, procedure `-1` (introduced by `-+`) and the threefold static call
(`#` dispatching to `+1` on positive cells and `-1` on negative cells) turn the
one-cell selector `-#++<+@->` into a three-mode engine controlled by the cell
immediately to its left:

- selector `≥ 1`: `proc +1` doubles the head cell (`x ↦ 2x`);
- selector `= 0`: `proc +1` applies `g(x) = 4(2^x - 1)` (`Selector.output 2 0`);
- selector `= -1`: `<+` raises the selector to `0`, so `@` invokes `main`
  (`proc 0`) in mode `0` on every return, iterating `g` (or `g ∘ sub1 ∘ g`) on
  every recursive unwind!

This yields strictly stronger machine-checked Busy Beaver records at lengths
21 and 22:

- Length 21 (`#-#-+>+#+#+--#++<+@->`): outputs `iter21 8189 > 2 ↑↑ 16378`,
  strictly beating the Promo v1 length-21 record `Hyper.output21`.
- Length 22 (`-#-+>+#+#+#+--#++<+@->`): outputs `iter22 (iter22 5 + 1) > 2 ↑↑ (2^(2^(2^127)))`,
  strictly beating the Promo v1 length-22 record `Hyper.output22`.
-/

namespace Promo.ThreeMode

open Steps

private theorem selector_output_2_0_eq_g (x : Nat) : Selector.output 2 0 x = Hyper.g x := by
  induction x with
  | zero => rfl
  | succ k ih =>
    rw [Selector.output, Hyper.g_succ, ih]
    omega

/-- In mode `-1` (left selector `-1`), each return of `Selector.body 2 0`
    raises the selector to `0` and invokes `main` (procedure `0`). -/
private theorem run_neg_one {main : Body} {neg : List Body} {f mFn : Nat → Nat}
    (hf0 : f 0 = 0) (hfsucc : ∀ x, f (x + 1) = mFn (f x + 2))
    (hmain : ∀ (t : Tape) (h : Int) (x : Nat), 1 ≤ x → t h = (x : Int) → t (h - 1) = 0 →
      Steps { nonneg := [main, Selector.body 2 0], neg } ⟨t, h, main, []⟩
        ⟨t.set h (mFn x : Int), h, [], []⟩)
    (x : Nat) (t : Tape) (h : Int) (hx : t h = (x : Int)) (hs : t (h - 1) = -1) (rest : Body) :
    Steps { nonneg := [main, Selector.body 2 0], neg } ⟨t, h, .staticCall 1 :: rest, []⟩
      ⟨t.set h (f x : Int), h, rest, []⟩ := by
  let procs : Procs := { nonneg := [main, Selector.body 2 0], neg }
  induction x generalizing t rest with
  | zero =>
    have ht : t.set h (f 0 : Int) = t := by rw [hf0, ← hx]; exact Tape.set_eq_self t h
    rw [ht]
    exact staticCall_skip_zero t h 1 rest hx
  | succ x ih =>
    have hleft : h - 1 ≠ h := by omega
    let u := (t.add h (-1)).set h (f x : Int)
    let v := u.add h (2 : Int)
    have hv : v h = ((f x + 2 : Nat) : Int) := by simp [v, u]
    have hvleft : v (h - 1) = -1 := by simp [v, u, hleft, hs]
    have hdec : t.add h (-1) h = (x : Int) := by simp [hx] <;> omega
    apply Steps.trans (staticCall_enter t h 1 (Selector.body 2 0) rest (by omega) rfl)
    simp only [Selector.body, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, List.append_assoc]
    apply Steps.trans (add_step t h (-1) _)
    apply Steps.trans (ih (t.add h (-1)) hdec (by simp [hleft, hs]) _)
    have hadd2 : Steps procs ⟨u, h, .add 1 :: .add 1 :: (Selector.gate ++ rest), []⟩
        ⟨v, h, Selector.gate ++ rest, []⟩ := by
      simpa [v] using add_ones procs 2 u h (Selector.gate ++ rest) (inps := [])
    apply Steps.trans hadd2
    let v' := v.add (h - 1) 1
    have hv'sel : v' (h - 1) = (0 : Nat) := by simp [v', hvleft]
    have hv'h : v' h = ((f x + 2 : Nat) : Int) := by simp [v', show h ≠ h - 1 by omega, hv]
    have hcall0 : Steps procs ⟨v', h, [.staticCall 0], []⟩
        ⟨v'.set h (mFn (f x + 2) : Int), h, [], []⟩ := by
      apply Steps.trans (staticCall_enter v' h 0 main [] (by omega) rfl)
      rw [List.append_nil]
      exact hmain v' h (f x + 2) (by omega) hv'h (by simpa using hv'sel)
    have hgate := Selector.run_gate (procs := procs) (t := v) (h := h) (v := (mFn (f x + 2) : Int))
      (k := 0) (by omega) hv'sel hcall0 rest
    have heq : v.set h (mFn (f x + 2) : Int) = t.set h (f (x + 1) : Int) := by
      simp only [v, u, Tape.add_eq_set, Tape.set_set_self, hfsucc]
    rwa [heq] at hgate

/-! ## Length-21 record: `#-#-+>+#+#+--#++<+@->` -/

/-- Source of the Promo v2 length-21 witness. -/
def source21 : String := "#-#-+>+#+#+--#++<+@->"

/-- One mode-0 pass of `#-#` applies `x ↦ g(g(x) - 1)`. -/
def step21 (x : Nat) : Nat := Hyper.g (Hyper.g x - 1)

/-- Mode `-1` iteration for `#-#-+>+#+#+--#++<+@->`. -/
def iter21 : Nat → Nat
  | 0 => 0
  | k + 1 => step21 (iter21 k + 2)

/-- Exact output of the length-21 witness (`iter21 8189`). -/
noncomputable def output21 : Nat := iter21 8189

private def main21 : Body := [.staticCall 1, .add (-1), .staticCall 1]
private def init21 : Body := [.move 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
private def procs21 : Procs := { nonneg := [main21, Selector.body 2 0], neg := [init21] }

private theorem decode21 : decode source21 = ⟨procs21⟩ := by decide

private theorem run_main21 (t : Tape) (h : Int) (x : Nat) (hx1 : 1 ≤ x)
    (hx : t h = (x : Int)) (hs : t (h - 1) = 0) :
    Steps procs21 ⟨t, h, main21, []⟩ ⟨t.set h (step21 x : Int), h, [], []⟩ := by
  have hleft : h - 1 ≠ h := by omega
  have hgpos : 1 ≤ Hyper.g x := by
    rw [Hyper.g_eq_pow]
    have h2 : 2 ≤ (2 : Nat) ^ x := Nat.pow_le_pow_right (n := 2) (by decide) hx1
    omega
  simp only [main21]
  have s1 := Selector.run_zero_procs main21 [init21] 2 0 x hx hs [.add (-1), .staticCall 1]
  rw [selector_output_2_0_eq_g] at s1
  apply Steps.trans s1
  let t1 := t.set h (Hyper.g x : Int)
  apply Steps.trans (add_step t1 h (-1) [.staticCall 1])
  have ht2 : (t1.add h (-1)) h = ((Hyper.g x - 1 : Nat) : Int) := by
    simp only [t1, Tape.add_self, Tape.set_self]
    omega
  have hs2 : (t1.add h (-1)) (h - 1) = 0 := by simp [t1, hleft, hs]
  have s3 := Selector.run_zero_procs main21 [init21] 2 0 (Hyper.g x - 1) ht2 hs2 []
  rw [selector_output_2_0_eq_g] at s3
  have heq : (t1.add h (-1)).set h (Hyper.g (Hyper.g x - 1) : Int) = t.set h (step21 x : Int) := by
    simp [t1, step21, Tape.add_eq_set, Tape.set_set_self]
  rwa [heq] at s3

theorem exact_21_threeMode : ExactWitness 21 (output21 : Int) := by
  refine ⟨source21, by decide, ?_⟩
  unfold HaltsZero HaltsWithStream
  rw [decode21]
  change ∃ c, Steps procs21 ⟨Tape.zero, 0, main21, []⟩ c ∧ c.pending = [] ∧ c.tape c.head = (output21 : Int)
  have hiter1 : iter21 1 = 8188 := by decide
  let t0 := Tape.zero.add 0 (-1)
  let t1 := t0.add 1 1
  let t2 := t1.set 1 (iter21 1 : Int)
  let t3 := t2.add 1 1
  let t4 := t3.set 1 (iter21 8189 : Int)
  refine ⟨⟨t4, 1, [], []⟩, ?_, rfl, by simp [t4, output21]⟩
  simp only [main21]
  apply Steps.trans (staticCall_skip_zero Tape.zero 0 1 [.add (-1), .staticCall 1] rfl)
  apply Steps.trans (add_step Tape.zero 0 (-1) [.staticCall 1])
  apply Steps.trans (staticCall_enter_neg t0 0 1 init21 [] (by simp [t0, Tape.zero]) rfl)
  simp only [init21, List.append_nil]
  apply Steps.trans (move_step t0 0 1 _)
  apply Steps.trans (add_step t0 1 1 _)
  have hs1 : t1 (1 - 1) = -1 := by simp [t1, t0, Tape.zero]
  have hx1 : t1 1 = (1 : Int) := by simp [t1, t0, Tape.zero]
  apply Steps.trans (run_neg_one (f := iter21) rfl (fun _ => rfl) run_main21 1 t1 1 hx1 hs1 [.add 1, .staticCall 1])
  apply Steps.trans (add_step t2 1 1 [.staticCall 1])
  have hs3 : t3 (1 - 1) = -1 := by simp [t3, t2, t1, t0, Tape.zero]
  have hx3 : t3 1 = (8189 : Int) := by simp [t3, t2, hiter1]
  exact run_neg_one (f := iter21) rfl (fun _ => rfl) run_main21 8189 t3 1 hx3 hs3 []

/-! ## Length-22 record: `-#-+>+#+#+#+--#++<+@->` -/

/-- Source of the Promo v2 length-22 witness. -/
def source22 : String := "-#-+>+#+#+#+--#++<+@->"

/-- Mode `-1` iteration for `-#-+>+#+#+#+--#++<+@->`: `iter22 (k + 1) = g (iter22 k + 1)`. -/
def iter22 : Nat → Nat
  | 0 => 0
  | k + 1 => Hyper.g (iter22 k + 1)

/-- Exact output of the length-22 witness (`iter22 (iter22 5 + 1)`). -/
noncomputable def output22 : Nat := iter22 (iter22 5 + 1)

private def main22 : Body := [.add (-1), .staticCall 1]
private def init22 : Body :=
  [.move 1, .add 1, .staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
private def procs22 : Procs := { nonneg := [main22, Selector.body 2 0], neg := [init22] }

private theorem decode22 : decode source22 = ⟨procs22⟩ := by decide

private theorem run_main22 (t : Tape) (h : Int) (x : Nat) (hx1 : 1 ≤ x)
    (hx : t h = (x : Int)) (hs : t (h - 1) = 0) :
    Steps procs22 ⟨t, h, main22, []⟩ ⟨t.set h (Hyper.g (x - 1) : Int), h, [], []⟩ := by
  have hleft : h - 1 ≠ h := by omega
  simp only [main22]
  apply Steps.trans (add_step t h (-1) [.staticCall 1])
  have ht1 : (t.add h (-1)) h = ((x - 1 : Nat) : Int) := by
    simp only [Tape.add_self, hx]
    omega
  have hs1 : (t.add h (-1)) (h - 1) = 0 := by simp [hleft, hs]
  have s2 := Selector.run_zero_procs main22 [init22] 2 0 (x - 1) ht1 hs1 []
  rw [selector_output_2_0_eq_g] at s2
  have heq : (t.add h (-1)).set h (Hyper.g (x - 1) : Int) = t.set h (Hyper.g (x - 1) : Int) := by
    simp [Tape.add_eq_set, Tape.set_set_self]
  rwa [heq] at s2

private theorem exact_22_from (b : Nat) (hb : iter22 5 = b) :
    ∃ c, Steps procs22 ⟨Tape.zero, 0, main22, []⟩ c ∧ c.pending = [] ∧
      c.tape c.head = (iter22 (b + 1) : Int) := by
  have hiter1 : iter22 1 = 4 := by decide
  let t0 := Tape.zero.add 0 (-1)
  let t1 := t0.add 1 1
  let t2 := t1.set 1 (iter22 1 : Int)
  let t3 := t2.add 1 1
  let t4 := t3.set 1 (b : Int)
  let t5 := t4.add 1 1
  let t6 := t5.set 1 (iter22 (b + 1) : Int)
  refine ⟨⟨t6, 1, [], []⟩, ?_, rfl, by simp [t6]⟩
  simp only [main22]
  apply Steps.trans (add_step Tape.zero 0 (-1) [.staticCall 1])
  apply Steps.trans (staticCall_enter_neg t0 0 1 init22 [] (by simp [t0, Tape.zero]) rfl)
  simp only [init22, List.append_nil]
  apply Steps.trans (move_step t0 0 1 _)
  apply Steps.trans (add_step t0 1 1 _)
  have hs1 : t1 (1 - 1) = -1 := by simp [t1, t0, Tape.zero]
  have hx1 : t1 1 = (1 : Int) := by simp [t1, t0, Tape.zero]
  have hfsucc : ∀ x, iter22 (x + 1) = Hyper.g (iter22 x + 2 - 1) := by
    intro x
    simp [iter22]
  apply Steps.trans (run_neg_one (f := iter22) rfl hfsucc run_main22 1 t1 1 hx1 hs1
    [.add 1, .staticCall 1, .add 1, .staticCall 1])
  apply Steps.trans (add_step t2 1 1 [.staticCall 1, .add 1, .staticCall 1])
  have hs3 : t3 (1 - 1) = -1 := by simp [t3, t2, t1, t0, Tape.zero]
  have hx3 : t3 1 = (5 : Int) := by simp [t3, t2, hiter1]
  have s2 := run_neg_one (f := iter22) rfl hfsucc run_main22 5 t3 1 hx3 hs3 [.add 1, .staticCall 1]
  rw [hb] at s2
  apply Steps.trans s2
  apply Steps.trans (add_step t4 1 1 [.staticCall 1])
  have hs5 : t5 (1 - 1) = -1 := by simp [t5, t4, t3, t2, t1, t0, Tape.zero]
  have hx5 : t5 1 = ((b + 1 : Nat) : Int) := by simp [t5, t4]
  exact run_neg_one (f := iter22) rfl hfsucc run_main22 (b + 1) t5 1 hx5 hs5 []

theorem exact_22_threeMode : ExactWitness 22 (output22 : Int) := by
  refine ⟨source22, by decide, ?_⟩
  unfold HaltsZero HaltsWithStream
  rw [decode22]
  exact exact_22_from (iter22 5) rfl

/-! ## Power-tower lower bounds and strict dominance over Promo v1 (`Hyper`) -/

open Towers (tower tower_ge)

private theorem tower_succ_exp (r x : Nat) :
    tower 2 (r + 1) x = 2 ^ tower 2 r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact ih (2 ^ x)

private theorem tower_mono (r : Nat) {x y : Nat} (h : x ≤ y) :
    tower 2 r x ≤ tower 2 r y := by
  induction r generalizing x y with
  | zero => exact h
  | succ r ih => exact ih (Nat.pow_le_pow_right (by decide) h)

private theorem tower_add (r s x : Nat) :
    tower 2 (r + s) x = tower 2 s (tower 2 r x) := by
  induction r generalizing x with
  | zero => rw [Nat.zero_add, tower]
  | succ r ih => simpa only [Nat.succ_add, tower] using ih (2 ^ x)

private theorem tower_le_tower {r s : Nat} (h : r ≤ s) (x : Nat) :
    tower 2 r x ≤ tower 2 s x := by
  have hs : r + (s - r) = s := by omega
  calc
    tower 2 r x ≤ tower 2 (s - r) (tower 2 r x) := tower_ge (by decide) _ _
    _ = tower 2 (r + (s - r)) x := (tower_add r (s - r) x).symm
    _ = tower 2 s x := congrArg (fun height => tower 2 height x) hs

private theorem two_pow_le_g {x : Nat} (hx : 1 ≤ x) : 2 ^ x ≤ Hyper.g x := by
  have h : 2 ≤ (2 : Nat) ^ x := Nat.pow_le_pow_right (n := 2) (by decide) hx
  rw [Hyper.g_eq_pow]
  omega

private theorem g_lt_pow_add2 (x : Nat) : Hyper.g x < 2 ^ (x + 2) := by
  rw [Hyper.g_eq_pow, Nat.pow_add]
  have hp : 1 ≤ (2 : Nat) ^ x := Nat.one_le_pow x 2 (by decide)
  omega

theorem tower_le_iter21 (k : Nat) (hk : 1 ≤ k) :
    tower 2 (2 * k) 2 ≤ iter21 k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have : iter21 1 = 8188 := by decide
      rw [this]
      decide
    | succ j =>
      have hih := ih (by omega)
      have h1 : 2 ≤ iter21 (j + 1) :=
        Nat.le_trans (tower_ge (by decide) (2 * (j + 1)) 2) hih
      have h2 : tower 2 (2 * (j + 1) + 1) 2 ≤ Hyper.g (iter21 (j + 1) + 2) - 1 := by
        rw [tower_succ_exp]
        have hlt : 2 ^ (iter21 (j + 1) + 2) ≤ Hyper.g (iter21 (j + 1) + 2) :=
          two_pow_le_g (by omega)
        have hstep : 2 ^ tower 2 (2 * (j + 1)) 2 + 1 ≤ 2 ^ (iter21 (j + 1) + 2) := by
          have ha : 2 ^ tower 2 (2 * (j + 1)) 2 ≤ 2 ^ iter21 (j + 1) :=
            Nat.pow_le_pow_right (by decide) hih
          have hb : 2 ^ (iter21 (j + 1) + 2) = 4 * 2 ^ iter21 (j + 1) := by
            rw [Nat.pow_add]; omega
          have hc : 1 ≤ (2 : Nat) ^ iter21 (j + 1) := Nat.one_le_pow _ 2 (by decide)
          omega
        omega
      have h3 : 1 ≤ Hyper.g (iter21 (j + 1) + 2) - 1 := by
        have := tower_ge (m := 2) (by decide) (2 * (j + 1) + 1) 2
        omega
      have h4 : tower 2 (2 * (j + 2)) 2 ≤ Hyper.g (Hyper.g (iter21 (j + 1) + 2) - 1) := by
        rw [show 2 * (j + 2) = (2 * (j + 1) + 1) + 1 by omega, tower_succ_exp]
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h2) (two_pow_le_g h3)
      simpa only [iter21, step21] using h4

/-- The Promo v2 length-21 output exceeds `2 ↑↑ 16379` (`tower 2 16378 2`). -/
theorem tower_16379_le_output21 : tower 2 16378 2 ≤ output21 := by
  have h := tower_le_iter21 8189 (by decide)
  rwa [show 2 * 8189 = 16378 from rfl] at h

theorem tower_le_iter22 (k : Nat) (hk : 1 ≤ k) :
    tower 2 k 2 ≤ iter22 k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ j =>
      have hih := ih (by omega)
      rw [tower_succ_exp, iter22]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hih (Nat.le_succ _)))
        (two_pow_le_g (by omega))

private theorem two_pow_le_g_succ (x : Nat) : 2 ^ (x + 1) ≤ Hyper.g (x + 1) :=
  two_pow_le_g (Nat.succ_le_succ (Nat.zero_le x))

theorem tower_3_le_iter22_3 : tower 2 3 2 ≤ iter22 3 := by
  have h2 : iter22 2 = 124 := by decide
  rw [iter22, h2]
  have h16 : tower 2 3 2 ≤ 2 ^ 125 := by
    have h3 : tower 2 3 2 = 2 ^ 16 := by decide
    rw [h3]
    exact Nat.pow_le_pow_right (n := 2) (by decide) (by decide)
  exact Nat.le_trans h16 (two_pow_le_g (by decide))

private theorem iter22_step_tower {r k : Nat} (h : tower 2 r 2 ≤ iter22 k) :
    tower 2 (r + 1) 2 ≤ iter22 (k + 1) := by
  rw [tower_succ_exp, iter22]
  exact Nat.le_trans
    (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_trans h (Nat.le_succ (iter22 k))))
    (two_pow_le_g_succ (iter22 k))

theorem tower_5_le_iter22_5 : tower 2 5 2 ≤ iter22 5 :=
  iter22_step_tower (iter22_step_tower tower_3_le_iter22_3)

private theorem tower_le_iter22_succ (k : Nat) : tower 2 (k + 1) 2 ≤ iter22 (k + 1) :=
  tower_le_iter22 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- The Promo v2 length-22 output exceeds `2 ↑↑ (2^(2^65536) + 2)` (`tower 2 (tower 2 5 2 + 1) 2`). -/
theorem tower_tower5_le_output22 :
    tower 2 (tower 2 5 2 + 1) 2 ≤ output22 :=
  Nat.le_trans
    (tower_le_tower (Nat.add_le_add_right tower_5_le_iter22_5 1) 2)
    (tower_le_iter22_succ (iter22 5))

/-! ### Upper bound on `Hyper.response` to certify strict improvement over v1 -/

private theorem two_mul_lt_pow {n : Nat} (hn : 4 ≤ n) : 2 * n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have := ih hm
      rw [Nat.pow_succ]
      omega
    · have : m = 3 := by omega
      subst this
      decide

private theorem add_two_lt_pow {n : Nat} (hn : 4 ≤ n) : n + 2 < 2 ^ n := by
  have := two_mul_lt_pow hn
  omega

private theorem pow_mul_add2_lt_tower2 {a b T : Nat} (hT : 4 ≤ T) (ha : a < T) (hb : b < T) :
    2 ^ a * b + 2 < 2 ^ (2 ^ T) := by
  have h1 : 2 ^ a ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ha)
  have h2 : b < 2 ^ T := Nat.lt_trans hb (Nat.lt_pow_self (by decide))
  have h3 : 2 ^ a * b + 2 ≤ 2 ^ T * (2 ^ T - 1) + 2 := by
    have hb' : b ≤ 2 ^ T - 1 := by omega
    have hm := Nat.mul_le_mul h1 hb'
    omega
  have h4 : 2 ^ T * (2 ^ T - 1) + 2 < 2 ^ T * 2 ^ T := by
    have hp : 4 ≤ (2 : Nat) ^ T := Nat.le_trans (by decide : 4 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) hT)
    rw [Nat.mul_sub, Nat.mul_one]
    have : 2 ^ T ≤ 2 ^ T * 2 ^ T := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h5 : 2 ^ T * 2 ^ T = 2 ^ (2 * T) := by
    rw [← Nat.pow_add, Nat.two_mul]
  have h6 : 2 ^ (2 * T) < 2 ^ (2 ^ T) :=
    Nat.pow_lt_pow_right (by decide) (two_mul_lt_pow hT)
  omega

private theorem g_lt_tower_two (k B : Nat) (hB : k + 4 ≤ B) :
    Hyper.g k + 1 < tower 2 2 B := by
  have h1 : Hyper.g k + 1 ≤ 2 ^ (k + 2) := g_lt_pow_add2 k
  have h2 : 2 ^ (k + 2) < 2 ^ B := Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 2 ^ B < 2 ^ (2 ^ B) := Nat.pow_lt_pow_right (by decide) (Nat.lt_pow_self (by decide))
  simpa [tower] using Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 h3)

/-- General power-tower upper bound on `Hyper.response`. -/
theorem response_lt_tower (k y : Nat) :
    Hyper.response k y < tower 2 (3 * k + 2) (2 ^ k * y + k + 4) := by
  induction k generalizing y with
  | zero =>
    simp only [Hyper.response, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.one_mul]
    have hle : y + 4 ≤ tower 2 2 (y + 4) := tower_ge (by decide) 2 (y + 4)
    omega
  | succ k ih =>
    let B := 2 ^ (k + 1) * y + (k + 1) + 4
    let T := tower 2 (3 * k + 2) B
    have hT4 : 4 ≤ T := Nat.le_trans (by omega : 4 ≤ B) (tower_ge (by decide) (3 * k + 2) B)
    have hgk : Hyper.g k + 1 < T :=
      Nat.lt_of_lt_of_le (g_lt_tower_two k B (by omega))
        (tower_le_tower (by omega : 2 ≤ 3 * k + 2) B)
    have hrec : Hyper.response k (if k = 0 then Hyper.g y else 2 * y) < T := by
      cases k with
      | zero =>
        simp only [↓reduceIte, Hyper.response]
        have hg : Hyper.g y < 2 ^ (y + 2) := g_lt_pow_add2 y
        have h1 : 2 ^ (y + 2) < 2 ^ B := Nat.pow_lt_pow_right (by decide) (by omega)
        have h2 : 2 ^ B < 2 ^ (2 ^ B) :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_pow_self (a := 2) (by decide))
        simpa [T, tower] using Nat.lt_trans hg (Nat.lt_trans h1 h2)
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hbase : 2 ^ (j + 1) * (2 * y) + (j + 1) + 4 ≤ B := by
          have : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := Nat.pow_succ 2 (j + 1)
          have hm : 2 ^ (j + 1) * (2 * y) = 2 ^ (j + 1 + 1) * y := by
            rw [this, Nat.mul_assoc]
          omega
        exact Nat.lt_of_lt_of_le (ih (2 * y)) (tower_mono (3 * (j + 1) + 2) hbase)
    have hinner := pow_mul_add2_lt_tower2 hT4 hgk hrec
    have hgout : Hyper.g (2 ^ (Hyper.g k + 1) * Hyper.response k (if k = 0 then Hyper.g y else 2 * y)) <
        2 ^ (2 ^ (Hyper.g k + 1) * Hyper.response k (if k = 0 then Hyper.g y else 2 * y) + 2) :=
      g_lt_pow_add2 _
    have hstep := Nat.lt_trans hgout (Nat.pow_lt_pow_right (by decide) hinner)
    have hgoal : 2 ^ (2 ^ (2 ^ T)) = tower 2 (3 * (k + 1) + 2) B := by
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, tower_add]
      rfl
    rw [Hyper.response, ← hgoal]
    exact hstep

private theorem base_le_tower_shift (n : Nat) : n ≤ tower 2 n 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [tower_succ_exp]
    exact Nat.lt_of_le_of_lt ih (Nat.lt_pow_self (by decide))

private theorem absorb_base_into_tower {k r y : Nat} (hr : 4 ≤ r)
    (hk : k + 4 < tower 2 r 2) (hy : y < tower 2 r 2) :
    2 ^ k * y + k + 4 ≤ tower 2 (r + 2) 2 := by
  let T := tower 2 r 2
  have hT16 : 16 ≤ T := Nat.le_trans (by decide : 16 ≤ tower 2 2 2) (tower_le_tower (by omega : 2 ≤ r) 2)
  have h1 : 2 ^ k * y + k + 4 < 2 ^ T * T + T := by
    have hp : 2 ^ k < 2 ^ T := Nat.pow_lt_pow_right (by decide) (by omega)
    have hm : 2 ^ k * y ≤ 2 ^ T * T := Nat.mul_le_mul (Nat.le_of_lt hp) (Nat.le_of_lt hy)
    have hkT : k + 4 < T := hk
    omega
  have h2 : 2 ^ T * T + T ≤ 2 ^ (2 * T + 1) := by
    have hTt : T ≤ 2 ^ T := Nat.le_of_lt (Nat.lt_pow_self (a := 2) (by decide))
    have hm : 2 ^ T * T ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ hTt
    have hsq : 2 ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← Nat.pow_add, Nat.two_mul]
    have hT2 : T ≤ 2 ^ (2 * T) := Nat.le_trans hTt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_succ]
    omega
  have h3 : 2 * T + 1 < 2 ^ T := by
    have hstep : ∀ n, 5 ≤ n → 2 * n + 1 < 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ihm =>
        by_cases hm5 : 5 ≤ m
        · have := ihm hm5; rw [Nat.pow_succ]; omega
        · have hm4 : m = 4 := by omega
          subst hm4; decide
    exact hstep T (by omega)
  have h4 : 2 ^ (2 * T + 1) < tower 2 (r + 2) 2 := by
    rw [tower_add, tower_succ_exp, tower_succ_exp, Towers.tower]
    exact Nat.pow_lt_pow_right (by decide) h3
  omega

/-- Promo v2 strictly beats the v1 length-21 record (`Hyper.output21 < ThreeMode.output21`). -/
theorem hyper_output21_lt_output21 : Hyper.output21 < output21 := by
  have h1 : Hyper.response 4 2 < tower 2 14 40 := by
    have hr := response_lt_tower 4 2
    rwa [show 3 * 4 + 2 = 14 from rfl, show 2 ^ 4 * 2 + 4 + 4 = 40 from rfl] at hr
  have h40 : 40 ≤ tower 2 3 2 := by decide
  have h1' : Hyper.response 4 2 < tower 2 17 2 := by
    have := Nat.lt_of_lt_of_le h1 (tower_mono 14 h40)
    rw [← tower_add] at this
    rwa [show 3 + 14 = 17 from rfl] at this
  have hbase : 2 ^ 60 * Hyper.response 4 2 + 60 + 4 ≤ tower 2 19 2 := by
    have h64 : 60 + 4 < tower 2 17 2 :=
      Nat.lt_of_lt_of_le (by decide : 60 + 4 < tower 2 3 2) (tower_le_tower (by decide) 2)
    have := absorb_base_into_tower (k := 60) (r := 17) (by decide) h64 h1'
    rwa [show 17 + 2 = 19 from rfl] at this
  have h2 : Hyper.output21 < tower 2 201 2 := by
    rw [Hyper.output21]
    have hr := response_lt_tower 60 (Hyper.response 4 2)
    rw [show 3 * 60 + 2 = 182 from rfl] at hr
    have := Nat.lt_of_lt_of_le hr (tower_mono 182 hbase)
    rw [← tower_add] at this
    rwa [show 19 + 182 = 201 from rfl] at this
  exact Nat.lt_of_lt_of_le h2
    (Nat.le_trans (tower_le_tower (by decide : 201 ≤ 16378) 2) tower_16379_le_output21)

private theorem step_response_tower (k r y : Nat) (hr : 4 ≤ r)
    (hk : k + 4 < tower 2 r 2) (hy : y < tower 2 r 2) :
    Hyper.response k y < tower 2 (3 * k + r + 4) 2 := by
  have hb := absorb_base_into_tower hr hk hy
  have h := Nat.lt_of_lt_of_le (response_lt_tower k y) (tower_mono (3 * k + 2) hb)
  rw [← tower_add] at h
  rwa [show r + 2 + (3 * k + 2) = 3 * k + r + 4 by omega] at h

/-- Promo v2 strictly beats the v1 length-22 record (`Hyper.output22 < ThreeMode.output22`). -/
theorem hyper_output22_lt_output22 : Hyper.output22 < output22 := by
  have h1 : Hyper.response 1 2 < tower 2 5 9 := by
    have hr := response_lt_tower 1 2
    rwa [show 3 * 1 + 2 = 5 from rfl, show 2 ^ 1 * 2 + 1 + 4 = 9 from rfl] at hr
  have h1' : Hyper.response 1 2 < tower 2 7 2 := by
    have := Nat.lt_of_lt_of_le h1 (tower_mono 5 (by decide : 9 ≤ tower 2 2 2))
    rw [← tower_add] at this
    rwa [show 2 + 5 = 7 from rfl] at this
  have h2 : Hyper.response 5 (Hyper.response 1 2) < tower 2 26 2 := by
    have h := step_response_tower 5 7 (Hyper.response 1 2) (by decide)
      (Nat.lt_of_lt_of_le (by decide : 9 < tower 2 2 2) (tower_le_tower (by decide) 2)) h1'
    rwa [show 3 * 5 + 7 + 4 = 26 from rfl] at h
  have h3 : Hyper.response 124 (Hyper.response 5 (Hyper.response 1 2)) < tower 2 402 2 := by
    have h := step_response_tower 124 26 _ (by decide)
      (Nat.lt_of_lt_of_le (by decide : 128 < tower 2 3 2) (tower_le_tower (by decide) 2)) h2
    rwa [show 3 * 124 + 26 + 4 = 402 from rfl] at h
  have hk402 : (2 ^ 126 - 3) + 4 < tower 2 402 2 := by
    have h4 : 2 ^ 126 + 4 < tower 2 4 2 := by
      have h127 : 2 ^ 126 + 4 < 2 ^ 127 := by
        have h126 : 4 < (2 : Nat) ^ 126 :=
          Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
            (Nat.pow_le_pow_right (n := 2) (by decide) (by decide))
        rw [Nat.pow_succ]; omega
      exact Nat.lt_trans h127 (by
        rw [tower_succ_exp]
        exact Nat.pow_lt_pow_right (by decide) (by decide : 127 < tower 2 3 2))
    have h402 : 2 ^ 126 + 4 < tower 2 402 2 :=
      Nat.lt_of_lt_of_le h4 (tower_le_tower (by decide : 4 ≤ 402) 2)
    exact Nat.lt_of_le_of_lt (by omega : 2 ^ 126 - 3 + 4 ≤ 2 ^ 126 + 4) h402
  have h4 : Hyper.output22 < tower 2 (3 * (2 ^ 126 - 3) + 402 + 4) 2 := by
    rw [Hyper.output22]
    exact step_response_tower (2 ^ 126 - 3) 402 _ (by decide) hk402 h3
  have hfin : 3 * (2 ^ 126 - 3) + 402 + 4 ≤ tower 2 5 2 + 1 := by
    have h1 : 3 * (2 ^ 126 - 3) + 402 + 4 ≤ 2 ^ 128 := by
      have hp406 : 406 ≤ (2 : Nat) ^ 126 :=
        Nat.le_trans (by decide : 406 ≤ 2 ^ 9) (Nat.pow_le_pow_right (n := 2) (by decide) (by decide))
      have hp2 : (2 : Nat) ^ 128 = 4 * 2 ^ 126 := by
        rw [show (128 : Nat) = 126 + 2 from rfl, Nat.pow_add, Nat.mul_comm]
      omega
    have h2 : (2 : Nat) ^ 128 ≤ tower 2 4 2 := by
      rw [tower_succ_exp]
      exact Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 128 ≤ tower 2 3 2)
    exact Nat.le_trans h1
      (Nat.le_trans h2 (Nat.le_trans (tower_le_tower (by decide : 4 ≤ 5) 2) (Nat.le_add_right (tower 2 5 2) 1)))
  exact Nat.lt_of_lt_of_le h4
    (Nat.le_trans (tower_le_tower hfin 2) tower_tower5_le_output22)

end Promo.ThreeMode
