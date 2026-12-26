import Promo.Semantics

namespace Promo

/-!
# Verified Execution Shortcuts for Promo v2

These lemmas prove exact algebraic summaries of common Promo v2 instruction sequences
and recursive procedures directly against the small-step `Steps` semantics.
They let Lean's kernel certify huge Busy Beaver witnesses in milliseconds without
unfolding billions of machine steps.
-/

namespace Steps

theorem add_step {procs : Procs} (t : Tape) (h d : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, .add d :: rest, inps⟩ ⟨t.add h d, h, rest, inps⟩ :=
  Steps.single (by rfl)

theorem move_step {procs : Procs} (t : Tape) (h d : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, .move d :: rest, inps⟩ ⟨t, h + d, rest, inps⟩ :=
  Steps.single (by rfl)

theorem input_step_cons {procs : Procs} (t : Tape) (h x : Int) (rest : List Instr) (xs : List Int) :
    Steps procs ⟨t, h, .input :: rest, x :: xs⟩ ⟨t.set h x, h, rest, xs⟩ :=
  Steps.single (by rfl)

theorem input_step_nil {procs : Procs} (t : Tape) (h : Int) (rest : List Instr) :
    Steps procs ⟨t, h, .input :: rest, []⟩ ⟨t.set h 0, h, rest, []⟩ :=
  Steps.single (by rfl)

theorem schedMove_step {procs : Procs} (t : Tape) (h d : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, .schedMove d :: rest, inps⟩ ⟨t, h + d, rest, inps⟩ :=
  Steps.single (by rfl)

theorem staticCall_skip_zero {procs : Procs} (t : Tape) (h : Int) (k : Nat) (rest : List Instr)
    {inps : List Int} (hz : t h = 0) :
    Steps procs ⟨t, h, .staticCall k :: rest, inps⟩ ⟨t, h, rest, inps⟩ :=
  Steps.single (by simp [step, hz])

theorem staticCall_enter {procs : Procs} (t : Tape) (h : Int) (k : Nat) (body rest : List Instr)
    {inps : List Int} (hpos : 0 < t h) (hget : getProc? procs (k : Int) = some body) :
    Steps procs ⟨t, h, .staticCall k :: rest, inps⟩ ⟨t, h, body ++ rest, inps⟩ :=
  Steps.single (by simp [step, hpos, hget])

theorem staticCall_enter_neg {procs : Procs} (t : Tape) (h : Int) (k : Nat) (body rest : List Instr)
    {inps : List Int} (hneg : t h < 0) (hget : getProc? procs (-(k : Int)) = some body) :
    Steps procs ⟨t, h, .staticCall k :: rest, inps⟩ ⟨t, h, body ++ rest, inps⟩ :=
  Steps.single (by
    have hnpos : ¬ (0 < t h) := by omega
    simp [step, hnpos, hneg, hget])

theorem staticCall_skip_pos_absent {procs : Procs} (t : Tape) (h : Int) (k : Nat) (rest : List Instr)
    {inps : List Int} (hpos : 0 < t h) (hget : getProc? procs (k : Int) = none) :
    Steps procs ⟨t, h, .staticCall k :: rest, inps⟩ ⟨t, h, rest, inps⟩ :=
  Steps.single (by simp [step, hpos, hget])

theorem staticCall_skip_neg_absent {procs : Procs} (t : Tape) (h : Int) (k : Nat) (rest : List Instr)
    {inps : List Int} (hneg : t h < 0) (hget : getProc? procs (-(k : Int)) = none) :
    Steps procs ⟨t, h, .staticCall k :: rest, inps⟩ ⟨t, h, rest, inps⟩ :=
  Steps.single (by
    have hnpos : ¬ (0 < t h) := by omega
    simp [step, hnpos, hneg, hget])

theorem dynCall_enter {procs : Procs} (t : Tape) (h : Int) (n : Nat) (k : Nat)
    (body rest : List Instr) {inps : List Int}
    (hk : t h = (k : Int)) (hnz : t (h + (n : Int)) ≠ 0) (hget : getProc? procs (k : Int) = some body) :
    Steps procs ⟨t, h, .dynCall n :: rest, inps⟩ ⟨t, h + (n : Int), body ++ .schedMove (-(n : Int)) :: rest, inps⟩ :=
  Steps.single (by
    have hnneg : ¬ ((k : Int) < 0) := by omega
    simp [step, hk, hnneg, hnz, hget])

theorem dynCall_enter_neg {procs : Procs} (t : Tape) (h : Int) (n : Nat) (k : Int)
    (body rest : List Instr) {inps : List Int}
    (hneg : k < 0) (hk : t h = k) (hnz : t (h + -(n : Int)) ≠ 0) (hget : getProc? procs k = some body) :
    Steps procs ⟨t, h, .dynCall n :: rest, inps⟩ ⟨t, h + -(n : Int), body ++ .schedMove (n : Int) :: rest, inps⟩ :=
  Steps.single (by simp [step, hk, hneg, hnz, hget])

theorem dynCall_skip_absent {procs : Procs} (t : Tape) (h : Int) (n : Nat) (k : Nat)
    (rest : List Instr) {inps : List Int}
    (hk : t h = (k : Int)) (hget : getProc? procs (k : Int) = none) :
    Steps procs ⟨t, h, .dynCall n :: rest, inps⟩ ⟨t, h + (n : Int), .schedMove (-(n : Int)) :: rest, inps⟩ :=
  Steps.single (by
    have hnneg : ¬ ((k : Int) < 0) := by omega
    by_cases hnz : t (h + (n : Int)) ≠ 0
    · simp [step, hk, hnneg, hnz, hget]
    · simp [step, hk, hnneg, hnz])

theorem dynCall_skip_absent_neg {procs : Procs} (t : Tape) (h : Int) (n : Nat) (k : Int)
    (rest : List Instr) {inps : List Int}
    (hneg : k < 0) (hk : t h = k) (hget : getProc? procs k = none) :
    Steps procs ⟨t, h, .dynCall n :: rest, inps⟩ ⟨t, h + -(n : Int), .schedMove (n : Int) :: rest, inps⟩ :=
  Steps.single (by
    by_cases hnz : t (h + -(n : Int)) ≠ 0
    · simp [step, hk, hneg, hnz, hget]
    · simp [step, hk, hneg, hnz])

theorem dynCall_skip_zero {procs : Procs} (t : Tape) (h : Int) (n : Nat) (rest : List Instr)
    {inps : List Int} (hge : 0 ≤ t h) (hz : t (h + (n : Int)) = 0) :
    Steps procs ⟨t, h, .dynCall n :: rest, inps⟩ ⟨t, h + (n : Int), .schedMove (-(n : Int)) :: rest, inps⟩ :=
  Steps.single (by
    have hnneg : ¬ (t h < 0) := by omega
    simp [step, hnneg, hz])

theorem dynCall_skip_zero_neg {procs : Procs} (t : Tape) (h : Int) (n : Nat) (rest : List Instr)
    {inps : List Int} (hneg : t h < 0) (hz : t (h + -(n : Int)) = 0) :
    Steps procs ⟨t, h, .dynCall n :: rest, inps⟩ ⟨t, h + -(n : Int), .schedMove (n : Int) :: rest, inps⟩ :=
  Steps.single (by simp [step, hneg, hz])

/-- Executing `n` consecutive `+` instructions adds `n` to the current cell. -/
theorem add_ones (procs : Procs) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, List.replicate n (.add 1) ++ rest, inps⟩ ⟨t.add h (n : Int), h, rest, inps⟩ := by
  induction n generalizing t with
  | zero =>
    simp [Tape.add_zero_eq]
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.add_step t h 1 _)
    have hrest := ih (t.add h 1)
    rw [Tape.add_add_self] at hrest
    have heq : (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Executing `n` consecutive `-` instructions subtracts `n` from the current cell. -/
theorem sub_ones (procs : Procs) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, List.replicate n (.add (-1)) ++ rest, inps⟩ ⟨t.add h (-(n : Int)), h, rest, inps⟩ := by
  induction n generalizing t with
  | zero =>
    simp [Tape.add_zero_eq]
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.add_step t h (-1) _)
    have hrest := ih (t.add h (-1))
    rw [Tape.add_add_self] at hrest
    have heq : (-1 : Int) + -(k : Int) = -((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Executing `n` consecutive `>` instructions moves the head right by `n`. -/
theorem move_rights (procs : Procs) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, List.replicate n (.move 1) ++ rest, inps⟩ ⟨t, h + (n : Int), rest, inps⟩ := by
  induction n generalizing h with
  | zero =>
    simp
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.move_step t h 1 _)
    have hrest := ih (h + 1)
    have heq : h + 1 + (k : Int) = h + ((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Executing `n` consecutive `<` instructions moves the head left by `n`. -/
theorem move_lefts (procs : Procs) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, List.replicate n (.move (-1)) ++ rest, inps⟩ ⟨t, h - (n : Int), rest, inps⟩ := by
  induction n generalizing h with
  | zero =>
    simp
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.move_step t h (-1) _)
    have hrest := ih (h + (-1))
    have heq : h + (-1) - (k : Int) = h - ((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Verified linear multiplier procedure:
    If procedure `+p` has body `[-, staticCall p, +^m]`, then calling `staticCall p`
    on a cell holding nonnegative integer `x : Nat` sets that cell to `m * x`
    and leaves all other cells and the head unchanged. -/
theorem mul_proc_spec {procs : Procs} {p m : Nat}
    (hproc : getProc? procs (p : Int) = some (.add (-1) :: .staticCall p :: List.replicate m (.add 1)))
    (x : Nat) (t : Tape) (h : Int) (hx : t h = (x : Int)) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, .staticCall p :: rest, inps⟩ ⟨t.set h ((m * x : Nat) : Int), h, rest, inps⟩ := by
  induction x generalizing t rest with
  | zero =>
    have hs := Steps.staticCall_skip_zero (procs := procs) t h p rest (inps := inps) (by simpa using hx)
    have ht : t.set h ((m * 0 : Nat) : Int) = t := by
      simp [← hx, Tape.set_eq_self]
    rw [ht]
    exact hs
  | succ k ih =>
    have hpos : 0 < t h := by omega
    apply Steps.trans (Steps.staticCall_enter t h p _ rest hpos hproc)
    simp only [List.cons_append]
    apply Steps.trans (Steps.add_step t h (-1) _)
    have hx' : (t.add h (-1)) h = (k : Int) := by
      simp [hx]; omega
    have hrec := ih (t.add h (-1)) hx' (List.replicate m (.add 1) ++ rest)
    apply Steps.trans hrec
    apply Steps.trans (Steps.add_ones procs m _ h rest)
    have ht : ((t.add h (-1)).set h ((m * k : Nat) : Int)).add h (m : Int) =
              t.set h ((m * (k + 1) : Nat) : Int) := by
      rw [Tape.add_eq_set, Tape.add_eq_set, Tape.set_set_self, Tape.set_set_self]
      simp only [Tape.set_self]
      have hmul : ((m * k : Nat) : Int) + (m : Int) = ((m * (k + 1) : Nat) : Int) := by
        rw [Nat.mul_succ]; push_cast; omega
      rw [hmul]
    rw [ht]
    exact Steps.refl _ _

/-- Iterated affine recurrence `iterAffine m k`: `f(0) = 0`, `f(k+1) = m * (f(k) + 1)`.
    For `m = 2`, `iterAffine 2 k = 2^(k+1) - 2`.
    For `m = 3`, `iterAffine 3 k = (3^(k+1) - 3) / 2`. -/
def iterAffine (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => m * (iterAffine m k + 1)

theorem iterAffine_two (k : Nat) : iterAffine 2 k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [iterAffine]
    have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem iterAffine_two_eq (k : Nat) : iterAffine 2 k = 2 ^ (k + 1) - 2 := by
  have := iterAffine_two k
  omega

/-- Verified exponential affine-iteration procedure:
    If procedure `+p` has body `[-, staticCall p, +, staticCall q]` and procedure `+q`
    multiplies the current cell by `m` on nonnegative inputs, then calling `staticCall p`
    on a cell holding `x : Nat` sets that cell to `iterAffine m x`. -/
theorem affine_proc_spec {procs : Procs} {p q m : Nat}
    (hp : getProc? procs (p : Int) = some [.add (-1), .staticCall p, .add 1, .staticCall q])
    (hq : ∀ (y : Nat) (t : Tape) (h : Int) (rest : List Instr) (inps : List Int),
        t h = (y : Int) →
        Steps procs ⟨t, h, .staticCall q :: rest, inps⟩ ⟨t.set h ((m * y : Nat) : Int), h, rest, inps⟩)
    (x : Nat) (t : Tape) (h : Int) (hx : t h = (x : Int)) (rest : List Instr) {inps : List Int} :
    Steps procs ⟨t, h, .staticCall p :: rest, inps⟩ ⟨t.set h ((iterAffine m x : Nat) : Int), h, rest, inps⟩ := by
  induction x generalizing t rest with
  | zero =>
    have hs := Steps.staticCall_skip_zero (procs := procs) t h p rest (inps := inps) (by simpa using hx)
    have ht : t.set h ((iterAffine m 0 : Nat) : Int) = t := by
      simp [iterAffine, ← hx, Tape.set_eq_self]
    rw [ht]
    exact hs
  | succ k ih =>
    have hpos : 0 < t h := by omega
    apply Steps.trans (Steps.staticCall_enter t h p _ rest hpos hp)
    simp only [List.cons_append, List.nil_append]
    apply Steps.trans (Steps.add_step t h (-1) _)
    have hx' : (t.add h (-1)) h = (k : Int) := by
      simp [hx]; omega
    apply Steps.trans (ih (t.add h (-1)) hx' (.add 1 :: .staticCall q :: rest))
    apply Steps.trans (Steps.add_step _ h 1 _)
    have hy : (((t.add h (-1)).set h ((iterAffine m k : Nat) : Int)).add h 1) h =
              ((iterAffine m k + 1 : Nat) : Int) := by
      simp
    apply Steps.trans (hq (iterAffine m k + 1) _ h rest inps hy)
    have ht : ((((t.add h (-1)).set h ((iterAffine m k : Nat) : Int)).add h 1).set h
                ((m * (iterAffine m k + 1) : Nat) : Int)) =
              t.set h ((iterAffine m (k + 1) : Nat) : Int) := by
      simp only [iterAffine, Tape.add_eq_set, Tape.set_set_self]
    rw [ht]
    exact Steps.refl _ _

end Steps

end Promo
