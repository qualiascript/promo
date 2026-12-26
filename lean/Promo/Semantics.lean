import Promo.Syntax

namespace Promo

/-- Unbounded integer tape mapping integer addresses to integer values. -/
abbrev Tape := Int → Int

namespace Tape

def zero : Tape := fun _ => 0

/-- Add `delta` to the cell at address `addr`. -/
def add (t : Tape) (addr : Int) (delta : Int) : Tape :=
  fun a => if a = addr then t a + delta else t a

/-- Set the cell at address `addr` to `val`. -/
def set (t : Tape) (addr : Int) (val : Int) : Tape :=
  fun a => if a = addr then val else t a

@[simp] theorem add_self (t : Tape) (a d : Int) : t.add a d a = t a + d := by
  simp [add]

@[simp] theorem add_other (t : Tape) {a b : Int} (h : b ≠ a) (d : Int) :
    t.add a d b = t b := by
  simp [add, h]

@[simp] theorem set_self (t : Tape) (a v : Int) : t.set a v a = v := by
  simp [set]

@[simp] theorem set_other (t : Tape) {a b : Int} (h : b ≠ a) (v : Int) :
    t.set a v b = t b := by
  simp [set, h]

theorem add_zero_eq (t : Tape) (a : Int) : t.add a 0 = t := by
  funext b
  by_cases h : b = a <;> simp [add, h]

theorem add_add_self (t : Tape) (a d1 d2 : Int) :
    (t.add a d1).add a d2 = t.add a (d1 + d2) := by
  funext b
  by_cases h : b = a <;> simp [add, h, Int.add_assoc]

theorem add_eq_set (t : Tape) (a d : Int) :
    t.add a d = t.set a (t a + d) := by
  funext b
  by_cases h : b = a <;> simp [add, set, h]

theorem set_set_self (t : Tape) (a v1 v2 : Int) :
    (t.set a v1).set a v2 = t.set a v2 := by
  funext b
  by_cases h : b = a <;> simp [set, h]

theorem set_eq_self (t : Tape) (a : Int) :
    t.set a (t a) = t := by
  funext b
  by_cases h : b = a <;> simp [set, h]

theorem add_comm (t : Tape) {a b : Int} (h : a ≠ b) (d1 d2 : Int) :
    (t.add a d1).add b d2 = (t.add b d2).add a d1 := by
  funext c
  by_cases h1 : c = a
  · subst h1; simp [add, h]
  · by_cases h2 : c = b
    · subst h2; simp [add, h1]
    · simp [add, h1, h2]

end Tape

/-- Machine configuration: shared tape, head position, pending instructions, and remaining input stream. -/
structure Config where
  tape : Tape
  head : Int
  pending : List Instr
  inputs : List Int := []

/-- Look up integer-labeled procedure `k : Int` in the procedure table. -/
def getProc? (procs : Procs) : Int → Option Body
  | .ofNat n   => procs.nonneg[n]?
  | .negSucc n => procs.neg[n]?

@[simp] theorem getProc?_ofNat (procs : Procs) (n : Nat) :
    getProc? procs (n : Int) = procs.nonneg[n]? := rfl

@[simp] theorem getProc?_negSucc (procs : Procs) (n : Nat) :
    getProc? procs (Int.negSucc n) = procs.neg[n]? := rfl

theorem getProc?_neg_nat (procs : Procs) {k : Nat} (hk : 1 ≤ k) :
    getProc? procs (-(k : Int)) = procs.neg[k - 1]? := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- Exact single-step transition function of Promo v2 (PROMO.md). -/
def step (procs : Procs) (c : Config) : Option Config :=
  match c.pending with
  | [] => none
  | .add d :: rest =>
    some { tape := c.tape.add c.head d, head := c.head, pending := rest, inputs := c.inputs }
  | .move d :: rest =>
    some { tape := c.tape, head := c.head + d, pending := rest, inputs := c.inputs }
  | .input :: rest =>
    match c.inputs with
    | [] =>
      some { tape := c.tape.set c.head 0, head := c.head, pending := rest, inputs := [] }
    | x :: xs =>
      some { tape := c.tape.set c.head x, head := c.head, pending := rest, inputs := xs }
  | .staticCall k :: rest =>
    let v := c.tape c.head
    if 0 < v then
      match getProc? procs (k : Int) with
      | some body => some { tape := c.tape, head := c.head, pending := body ++ rest, inputs := c.inputs }
      | none      => some { tape := c.tape, head := c.head, pending := rest, inputs := c.inputs }
    else if v < 0 then
      match getProc? procs (-(k : Int)) with
      | some body => some { tape := c.tape, head := c.head, pending := body ++ rest, inputs := c.inputs }
      | none      => some { tape := c.tape, head := c.head, pending := rest, inputs := c.inputs }
    else
      some { tape := c.tape, head := c.head, pending := rest, inputs := c.inputs }
  | .dynCall n :: rest =>
    let k := c.tape c.head
    let delta : Int := if k < 0 then -(n : Int) else (n : Int)
    let head' := c.head + delta
    let ret := Instr.schedMove (-delta) :: rest
    if c.tape head' ≠ 0 then
      match getProc? procs k with
      | some body => some { tape := c.tape, head := head', pending := body ++ ret, inputs := c.inputs }
      | none      => some { tape := c.tape, head := head', pending := ret, inputs := c.inputs }
    else
      some { tape := c.tape, head := head', pending := ret, inputs := c.inputs }
  | .schedMove d :: rest =>
    some { tape := c.tape, head := c.head + d, pending := rest, inputs := c.inputs }

/-- Initial configuration for a decoded program on an input stream `inps`.
    The tape starts all zeros; each `><` pops the next integer (defaulting to `0` once exhausted). -/
def initConfig (p : Program) (inps : List Int) : Config :=
  { tape := Tape.zero
    head := 0
    pending := (getProc? p.procs 0).getD []
    inputs := inps }

/-- Exact `n`-step execution relation. -/
inductive StepN (procs : Procs) : Nat → Config → Config → Prop where
  | refl (c : Config) : StepN procs 0 c c
  | tail {n : Nat} {c1 c2 c3 : Config} :
      step procs c1 = some c2 → StepN procs n c2 c3 → StepN procs (n + 1) c1 c3

/-- Reflexive-transitive closure of `step`. -/
def Steps (procs : Procs) (c1 c2 : Config) : Prop :=
  ∃ n, StepN procs n c1 c2

namespace StepN

theorem single {procs : Procs} {c1 c2 : Config} (h : step procs c1 = some c2) :
    StepN procs 1 c1 c2 :=
  .tail h (.refl c2)

theorem trans {procs : Procs} {n m : Nat} {c1 c2 c3 : Config}
    (h1 : StepN procs n c1 c2) (h2 : StepN procs m c2 c3) :
    StepN procs (n + m) c1 c3 := by
  induction h1 with
  | refl _ =>
    simpa [Nat.zero_add] using h2
  | tail hstep _ ih =>
    have := StepN.tail hstep (ih h2)
    simpa [Nat.add_right_comm, Nat.add_assoc] using this

theorem deterministic {procs : Procs} {n : Nat} {c c1 c2 : Config}
    (h1 : StepN procs n c c1) (h2 : StepN procs n c c2) : c1 = c2 := by
  induction h1 generalizing c2 with
  | refl _ =>
    cases h2; rfl
  | tail hs1 _ ih =>
    cases h2 with
    | tail hs2 h2' =>
      rw [hs1] at hs2
      injection hs2 with eq
      subst eq
      exact ih h2'

/-- Prefix framing for a single step: appending `suffix` to pending instructions commutes with `step`. -/
theorem step_append {procs : Procs} {t t' : Tape} {h h' : Int}
    {p p' suffix : List Instr} {inps inps' : List Int}
    (hs : step procs ⟨t, h, p, inps⟩ = some ⟨t', h', p', inps'⟩) :
    step procs ⟨t, h, p ++ suffix, inps⟩ = some ⟨t', h', p' ++ suffix, inps'⟩ := by
  cases p with
  | nil => simp [step] at hs
  | cons ins rest =>
    cases ins with
    | add d =>
      simp [step] at hs ⊢
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      trivial
    | move d =>
      simp [step] at hs ⊢
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      trivial
    | input =>
      cases inps with
      | nil =>
        simp [step] at hs ⊢
        rcases hs with ⟨rfl, rfl, rfl, rfl⟩
        trivial
      | cons x xs =>
        simp [step] at hs ⊢
        rcases hs with ⟨rfl, rfl, rfl, rfl⟩
        trivial
    | staticCall k =>
      simp only [step, List.cons_append] at hs ⊢
      by_cases hpos : 0 < t h
      · simp only [hpos, ↓reduceIte] at hs ⊢
        cases hget : getProc? procs (k : Int) with
        | none =>
          simp [hget] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl, rfl⟩
          trivial
        | some body =>
          simp [hget] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl, rfl⟩
          simp [List.append_assoc]
      · by_cases hneg : t h < 0
        · simp only [hpos, hneg, ↓reduceIte] at hs ⊢
          cases hget : getProc? procs (-(k : Int)) with
          | none =>
            simp [hget] at hs ⊢
            rcases hs with ⟨rfl, rfl, rfl, rfl⟩
            trivial
          | some body =>
            simp [hget] at hs ⊢
            rcases hs with ⟨rfl, rfl, rfl, rfl⟩
            simp [List.append_assoc]
        · simp only [hpos, hneg, ↓reduceIte] at hs ⊢
          simp at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl, rfl⟩
          trivial
    | dynCall n =>
      simp only [step, List.cons_append] at hs ⊢
      by_cases hnz : t (h + if t h < 0 then -(n : Int) else (n : Int)) = 0
      · simp [hnz] at hs ⊢
        rcases hs with ⟨rfl, rfl, rfl, rfl⟩
        trivial
      · simp [hnz] at hs ⊢
        cases hget : getProc? procs (t h) with
        | none =>
          simp [hget] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl, rfl⟩
          trivial
        | some body =>
          simp [hget] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl, rfl⟩
          simp [List.append_assoc]
    | schedMove d =>
      simp [step] at hs ⊢
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      trivial

/-- Framing lemma: any `n`-step execution from `p` to `p'` lifts to `p ++ suffix` to `p' ++ suffix`. -/
theorem frame {procs : Procs} {n : Nat} {t t' : Tape} {h h' : Int}
    {p p' : List Instr} {inps inps' : List Int} (suffix : List Instr)
    (hrun : StepN procs n ⟨t, h, p, inps⟩ ⟨t', h', p', inps'⟩) :
    StepN procs n ⟨t, h, p ++ suffix, inps⟩ ⟨t', h', p' ++ suffix, inps'⟩ := by
  generalize hc1 : (⟨t, h, p, inps⟩ : Config) = c1 at hrun
  generalize hc2 : (⟨t', h', p', inps'⟩ : Config) = c2 at hrun
  induction hrun generalizing t h p inps t' h' p' inps' with
  | refl c =>
    subst hc1
    injection hc2 with e1 e2 e3 e4
    subst e1; subst e2; subst e3; subst e4
    exact .refl _
  | @tail m c1 c2 c3 hs hrest ih =>
    subst hc1
    cases c2 with
    | mk t2 h2 p2 inps2 =>
      exact .tail (step_append hs) (ih rfl hc2)

theorem halting_step_none {procs : Procs} {c : Config} (hp : c.pending = []) :
    step procs c = none := by
  cases c with
  | mk t h p inps =>
    simp at hp
    subst hp
    rfl

theorem halted_unique_steps {procs : Procs} {n m : Nat} {c c1 c2 : Config}
    (h1 : StepN procs n c c1) (hp1 : c1.pending = [])
    (h2 : StepN procs m c c2) (hp2 : c2.pending = []) :
    n = m ∧ c1 = c2 := by
  induction h1 generalizing m with
  | refl _ =>
    cases h2 with
    | refl _ => exact ⟨rfl, rfl⟩
    | tail hs _ =>
      rw [halting_step_none hp1] at hs
      contradiction
  | tail hs1 h1' ih =>
    cases h2 with
    | refl _ =>
      rw [halting_step_none hp2] at hs1
      contradiction
    | tail hs2 h2' =>
      rw [hs1] at hs2
      injection hs2 with eq
      subst eq
      have ⟨hnm, hc⟩ := ih hp1 h2'
      exact ⟨congrArg (· + 1) hnm, hc⟩

end StepN

namespace Steps

theorem refl (procs : Procs) (c : Config) : Steps procs c c :=
  ⟨0, .refl c⟩

theorem single {procs : Procs} {c1 c2 : Config} (h : step procs c1 = some c2) :
    Steps procs c1 c2 :=
  ⟨1, .single h⟩

theorem trans {procs : Procs} {c1 c2 c3 : Config}
    (h1 : Steps procs c1 c2) (h2 : Steps procs c2 c3) :
    Steps procs c1 c3 := by
  rcases h1 with ⟨n, hn⟩
  rcases h2 with ⟨m, hm⟩
  exact ⟨n + m, hn.trans hm⟩

theorem frame {procs : Procs} {t t' : Tape} {h h' : Int}
    {p p' : List Instr} {inps inps' : List Int} (suffix : List Instr)
    (hrun : Steps procs ⟨t, h, p, inps⟩ ⟨t', h', p', inps'⟩) :
    Steps procs ⟨t, h, p ++ suffix, inps⟩ ⟨t', h', p' ++ suffix, inps'⟩ := by
  rcases hrun with ⟨n, hn⟩
  exact ⟨n, hn.frame suffix⟩

theorem frame_nil {procs : Procs} {t t' : Tape} {h h' : Int}
    {p : List Instr} {inps inps' : List Int} (suffix : List Instr)
    (hrun : Steps procs ⟨t, h, p, inps⟩ ⟨t', h', [], inps'⟩) :
    Steps procs ⟨t, h, p ++ suffix, inps⟩ ⟨t', h', suffix, inps'⟩ := by
  simpa using frame suffix hrun

end Steps

/-- A program halts on input stream `inps` with output `out` (the cell under the final head). -/
def HaltsWithStream (src : String) (inps : List Int) (out : Int) : Prop :=
  let p := decode src
  ∃ c : Config, Steps p.procs (initConfig p inps) c ∧ c.pending = [] ∧ c.tape c.head = out

/-- A program diverges on input stream `inps`: it can take arbitrarily many steps. -/
def DivergesStream (src : String) (inps : List Int) : Prop :=
  let p := decode src
  ∀ n : Nat, ∃ c : Config, StepN p.procs n (initConfig p inps) c

/-- Unary-input convenience predicate: `src` halts on single input `[inp]` (followed by zeros) with `out`. -/
def HaltsWith (src : String) (inp : Int) (out : Int) : Prop :=
  HaltsWithStream src [inp] out

/-- Unary-input divergence predicate: `src` diverges on single input `[inp]` (followed by zeros). -/
def Diverges (src : String) (inp : Int) : Prop :=
  DivergesStream src [inp]

/-- Zero-input halting predicate (all `><` inputs are `0`), used for Busy Beaver and Kolmogorov bounds. -/
def HaltsZero (src : String) (out : Int) : Prop :=
  HaltsWithStream src [] out

theorem haltsWithStream_unique {src : String} {inps : List Int} {out1 out2 : Int}
    (h1 : HaltsWithStream src inps out1) (h2 : HaltsWithStream src inps out2) : out1 = out2 := by
  rcases h1 with ⟨c1, ⟨n1, hn1⟩, hp1, ho1⟩
  rcases h2 with ⟨c2, ⟨n2, hn2⟩, hp2, ho2⟩
  have ⟨_, hc⟩ := StepN.halted_unique_steps hn1 hp1 hn2 hp2
  subst hc
  rw [← ho1, ← ho2]

theorem haltsWith_unique {src : String} {inp out1 out2 : Int}
    (h1 : HaltsWith src inp out1) (h2 : HaltsWith src inp out2) : out1 = out2 :=
  haltsWithStream_unique h1 h2

theorem not_haltsStream_and_divergesStream {src : String} {inps : List Int} {out : Int}
    (hh : HaltsWithStream src inps out) (hd : DivergesStream src inps) : False := by
  rcases hh with ⟨c1, ⟨n, hn⟩, hp1, _⟩
  rcases hd (n + 1) with ⟨c2, hn1⟩
  have split : ∀ (k : Nat) (a b : Config), StepN (decode src).procs (k + 1) a b →
      ∃ c_mid, StepN (decode src).procs k a c_mid ∧ (step (decode src).procs c_mid).isSome := by
    intro k
    induction k with
    | zero =>
      intro a b h
      cases h with
      | tail hs _ => exact ⟨a, .refl a, by simp [hs]⟩
    | succ k ih =>
      intro a b h
      cases h with
      | tail hs hrest =>
        rcases ih _ _ hrest with ⟨cm, hcm, hsome⟩
        exact ⟨cm, .tail hs hcm, hsome⟩
  rcases split n _ _ hn1 with ⟨cm, hcm, hsome⟩
  have heq := StepN.deterministic hn hcm
  subst heq
  rw [StepN.halting_step_none hp1] at hsome
  simp at hsome

theorem not_halts_and_diverges {src : String} {inp out : Int}
    (hh : HaltsWith src inp out) (hd : Diverges src inp) : False :=
  not_haltsStream_and_divergesStream hh hd

/-- Exact Promo v2 witness (all inputs 0): a word of exact length `n` that halts with output `z`. -/
def ExactWitness (n : Nat) (z : Int) : Prop :=
  ∃ src : String, progLen src = n ∧ HaltsZero src z

/-- Busy Beaver lower bound `BB(n) ≥ z`: some length-`n` halting Promo v2 word (all inputs 0) outputs at least `z`. -/
def BBGe (n : Nat) (z : Int) : Prop :=
  ∃ out : Int, z ≤ out ∧ ExactWitness n out

/-- Alias kept for compatibility with existing theorem statements. -/
abbrev IBBGe := BBGe

/-- Kolmogorov complexity upper bound `K(z) ≤ n`: some Promo v2 word of length at most `n` (all inputs 0) outputs `z`. -/
def KLe (z : Int) (n : Nat) : Prop :=
  ∃ src : String, progLen src ≤ n ∧ HaltsZero src z

/-- Alias kept for compatibility with existing theorem statements. -/
abbrev KiLe := KLe

theorem ExactWitness.toIBBGe {n : Nat} {z : Int} (h : ExactWitness n z) : BBGe n z :=
  ⟨z, Int.le_refl z, h⟩

theorem ExactWitness.toIBBGe_of_le {n : Nat} {z out : Int}
    (hle : z ≤ out) (h : ExactWitness n out) : BBGe n z :=
  ⟨out, hle, h⟩

theorem ExactWitness.toKiLe {n : Nat} {z : Int} (h : ExactWitness n z) : KLe z n := by
  rcases h with ⟨src, hl, hh⟩
  exact ⟨src, hl ▸ Nat.le_refl n, hh⟩

end Promo
