import Promo.Syntax
import Promo.Semantics

namespace Promo

/-!
# Executable Sparse-Tape Evaluator for Promo v2

Provides an executable step-bounded evaluator (with sparse association-list tape)
suitable for running Promo v2 programs from the Lean CLI (`promo-lean`) and testing
conformance against `promo.py`.
-/

abbrev SparseTape := List (Int × Int)

namespace SparseTape

def get (t : SparseTape) (a : Int) : Int :=
  match t.find? (fun p => p.1 == a) with
  | some (_, v) => v
  | none => 0

def set (t : SparseTape) (a v : Int) : SparseTape :=
  let rest := t.filter (fun p => p.1 != a)
  if v == 0 then rest else (a, v) :: rest

def add (t : SparseTape) (a d : Int) : SparseTape :=
  set t a (get t a + d)

end SparseTape

inductive EvalStatus where
  | halted (output : Int) (steps : Nat) (head : Int)
  | pending (steps : Nat) (head : Int)
  deriving Repr, DecidableEq

/-- Execute a decoded Promo v2 program on input stream `inps` up to `limit` small steps. -/
def runSmallStepStream (p : Program) (inps : List Int) (limit : Nat) : EvalStatus :=
  let initPending := (getProc? p.procs 0).getD []
  go limit 0 [] 0 initPending inps
where
  go : Nat → Nat → SparseTape → Int → List Instr → List Int → EvalStatus
    | _, steps, tape, head, [], _ =>
      .halted (SparseTape.get tape head) steps head
    | 0, steps, _, head, _ :: _, _ =>
      .pending steps head
    | fuel + 1, steps, tape, head, ins :: rest, inps =>
      match ins with
      | .add d =>
        go fuel (steps + 1) (SparseTape.add tape head d) head rest inps
      | .move d =>
        go fuel (steps + 1) tape (head + d) rest inps
      | .input =>
        match inps with
        | [] =>
          go fuel (steps + 1) (SparseTape.set tape head 0) head rest []
        | x :: xs =>
          go fuel (steps + 1) (SparseTape.set tape head x) head rest xs
      | .staticCall k =>
        let v := SparseTape.get tape head
        if 0 < v then
          match getProc? p.procs (k : Int) with
          | some body => go fuel (steps + 1) tape head (body ++ rest) inps
          | none      => go fuel (steps + 1) tape head rest inps
        else if v < 0 then
          match getProc? p.procs (-(k : Int)) with
          | some body => go fuel (steps + 1) tape head (body ++ rest) inps
          | none      => go fuel (steps + 1) tape head rest inps
        else
          go fuel (steps + 1) tape head rest inps
      | .dynCall n =>
        let k := SparseTape.get tape head
        let delta : Int := if k < 0 then -(n : Int) else (n : Int)
        let head' := head + delta
        let ret := Instr.schedMove (-delta) :: rest
        if SparseTape.get tape head' != 0 then
          match getProc? p.procs k with
          | some body => go fuel (steps + 1) tape head' (body ++ ret) inps
          | none      => go fuel (steps + 1) tape head' ret inps
        else
          go fuel (steps + 1) tape head' ret inps
      | .schedMove d =>
        go fuel (steps + 1) tape (head + d) rest inps

/-- Convenience wrapper for a single integer input `[inp]`. -/
def runSmallStep (p : Program) (inp : Int) (limit : Nat) : EvalStatus :=
  runSmallStepStream p [inp] limit

/-! ## Soundness of `runSmallStepStream` with respect to `Promo.Semantics` -/

namespace SparseTape

def toTape (t : SparseTape) : Tape := fun a => get t a

private theorem find?_filter_self (t : SparseTape) (a : Int) :
    (t.filter (fun p => p.1 != a)).find? (fun p => p.1 == a) = none := by
  induction t with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.1 = a
    · subst h; simp [ih]
    · have hne : (p.1 != a) = true := by simp [h]
      have hbeq : (p.1 == a) = false := by simp [h]
      simp [hne, hbeq, ih]

private theorem find?_filter_ne (t : SparseTape) {a b : Int} (hab : b ≠ a) :
    (t.filter (fun p => p.1 != a)).find? (fun p => p.1 == b) = t.find? (fun p => p.1 == b) := by
  induction t with
  | nil => rfl
  | cons p rest ih =>
    by_cases hpa : p.1 = a
    · have h1 : (p.1 != a) = false := by simp [hpa]
      have h2 : (p.1 == b) = false := by simp [hpa, hab.symm]
      simp [h1, h2, ih]
    · have h1 : (p.1 != a) = true := by simp [hpa]
      by_cases hpb : p.1 = b
      · have h2 : (p.1 == b) = true := by simp [hpb]
        simp [h1, h2]
      · have h2 : (p.1 == b) = false := by simp [hpb]
        simp [h1, h2, ih]

theorem get_set (t : SparseTape) (a v b : Int) :
    get (set t a v) b = if b = a then v else get t b := by
  unfold set get
  by_cases hba : b = a
  · subst hba
    by_cases hv : v = 0
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [find?_filter_self]
    · have hvb : (v == 0) = false := by simp [hv]
      simp [hvb]
  · by_cases hv : v = 0
    · subst hv; simp [hba, find?_filter_ne t hba]
    · have hvb : (v == 0) = false := by simp [hv]
      have hne : (a == b) = false := by simp [Ne.symm hba]
      simp [hvb, hne, hba, find?_filter_ne t hba]

theorem toTape_set (t : SparseTape) (a v : Int) :
    toTape (set t a v) = Tape.set (toTape t) a v := by
  funext b
  unfold toTape Tape.set
  exact get_set t a v b

theorem toTape_add (t : SparseTape) (a d : Int) :
    toTape (add t a d) = Tape.add (toTape t) a d := by
  funext b
  unfold toTape add Tape.add
  by_cases h : b = a <;> simp [get_set, h]

theorem toTape_nil : toTape [] = Tape.zero := rfl

end SparseTape

private theorem runSmallStepStream_go_sound (p : Program) :
    ∀ (fuel steps : Nat) (st : SparseTape) (head : Int) (pending : List Instr) (inps : List Int)
      (out : Int) (totalSteps : Nat) (finalHead : Int),
      runSmallStepStream.go p fuel steps st head pending inps = .halted out totalSteps finalHead →
      ∃ c' : Config, Steps p.procs ⟨st.toTape, head, pending, inps⟩ c' ∧
        c'.pending = [] ∧ c'.tape c'.head = out ∧ c'.head = finalHead := by
  intro fuel
  induction fuel with
  | zero =>
    intro steps st head pending inps out totalSteps finalHead hrun
    cases pending with
    | nil =>
      simp [runSmallStepStream.go] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨st.toTape, head, [], inps⟩, ⟨0, .refl _⟩, rfl, rfl, rfl⟩
    | cons ins rest =>
      simp [runSmallStepStream.go] at hrun
  | succ fuel ih =>
    intro steps st head pending inps out totalSteps finalHead hrun
    cases pending with
    | nil =>
      simp [runSmallStepStream.go] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨st.toTape, head, [], inps⟩, ⟨0, .refl _⟩, rfl, rfl, rfl⟩
    | cons ins rest =>
      cases ins with
      | add d =>
        simp only [runSmallStepStream.go] at hrun
        rcases ih (steps + 1) (st.add head d) head rest inps out totalSteps finalHead hrun with
          ⟨c', ⟨k, hk⟩, hpend, hout, hhead⟩
        rw [SparseTape.toTape_add] at hk
        exact ⟨c', ⟨k + 1, .tail (by simp [step]) hk⟩, hpend, hout, hhead⟩
      | move d =>
        simp only [runSmallStepStream.go] at hrun
        rcases ih (steps + 1) st (head + d) rest inps out totalSteps finalHead hrun with
          ⟨c', ⟨k, hk⟩, hpend, hout, hhead⟩
        exact ⟨c', ⟨k + 1, .tail (by simp [step]) hk⟩, hpend, hout, hhead⟩
      | input =>
        cases inps with
        | nil =>
          simp only [runSmallStepStream.go] at hrun
          rcases ih (steps + 1) (st.set head 0) head rest [] out totalSteps finalHead hrun with
            ⟨c', ⟨k, hk⟩, hpend, hout, hhead⟩
          rw [SparseTape.toTape_set] at hk
          exact ⟨c', ⟨k + 1, .tail (by simp [step]) hk⟩, hpend, hout, hhead⟩
        | cons x xs =>
          simp only [runSmallStepStream.go] at hrun
          rcases ih (steps + 1) (st.set head x) head rest xs out totalSteps finalHead hrun with
            ⟨c', ⟨k, hk⟩, hpend, hout, hhead⟩
          rw [SparseTape.toTape_set] at hk
          exact ⟨c', ⟨k + 1, .tail (by simp [step]) hk⟩, hpend, hout, hhead⟩
      | staticCall k =>
        simp only [runSmallStepStream.go] at hrun
        by_cases hpos : 0 < st.get head
        · simp only [hpos, ↓reduceIte] at hrun
          cases hget : getProc? p.procs (k : Int) with
          | none =>
            rw [hget] at hrun
            rcases ih (steps + 1) st head rest inps out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest, inps⟩ =
                some ⟨st.toTape, head, rest, inps⟩ := by
              simp [step, SparseTape.toTape, hpos, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
          | some body =>
            rw [hget] at hrun
            rcases ih (steps + 1) st head (body ++ rest) inps out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest, inps⟩ =
                some ⟨st.toTape, head, body ++ rest, inps⟩ := by
              simp [step, SparseTape.toTape, hpos, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
        · by_cases hneg : st.get head < 0
          · simp only [hpos, hneg, ↓reduceIte] at hrun
            cases hget : getProc? p.procs (-(k : Int)) with
            | none =>
              rw [hget] at hrun
              rcases ih (steps + 1) st head rest inps out totalSteps finalHead hrun with
                ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
              have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest, inps⟩ =
                  some ⟨st.toTape, head, rest, inps⟩ := by
                simp [step, SparseTape.toTape, hpos, hneg, hget]
              exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
            | some body =>
              rw [hget] at hrun
              rcases ih (steps + 1) st head (body ++ rest) inps out totalSteps finalHead hrun with
                ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
              have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest, inps⟩ =
                  some ⟨st.toTape, head, body ++ rest, inps⟩ := by
                simp [step, SparseTape.toTape, hpos, hneg, hget]
              exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
          · simp only [hpos, hneg, ↓reduceIte] at hrun
            rcases ih (steps + 1) st head rest inps out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest, inps⟩ =
                some ⟨st.toTape, head, rest, inps⟩ := by
              simp [step, SparseTape.toTape, hpos, hneg]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
      | dynCall n =>
        simp only [runSmallStepStream.go] at hrun
        let delta : Int := if st.get head < 0 then -(n : Int) else (n : Int)
        by_cases hnz : st.get (head + delta) = 0
        · have hb : (st.get (head + delta) != 0) = false := by simp [hnz]
          change (if (st.get (head + delta) != 0) = true then _ else _) = _ at hrun
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
          rcases ih (steps + 1) st (head + delta) (.schedMove (-delta) :: rest) inps out totalSteps finalHead hrun with
            ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
          have hstep : step p.procs ⟨st.toTape, head, .dynCall n :: rest, inps⟩ =
              some ⟨st.toTape, head + delta, .schedMove (-delta) :: rest, inps⟩ := by
            dsimp only [delta] at hnz ⊢
            by_cases hlt : st.get head < 0 <;> simp [step, SparseTape.toTape, hlt] at hnz ⊢ <;> simp [hnz]
          exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
        · have hb : (st.get (head + delta) != 0) = true := by simp [hnz]
          change (if (st.get (head + delta) != 0) = true then _ else _) = _ at hrun
          simp only [hb, ↓reduceIte] at hrun
          cases hget : getProc? p.procs (st.get head) with
          | none =>
            rw [hget] at hrun
            rcases ih (steps + 1) st (head + delta) (.schedMove (-delta) :: rest) inps out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .dynCall n :: rest, inps⟩ =
                some ⟨st.toTape, head + delta, .schedMove (-delta) :: rest, inps⟩ := by
              dsimp only [delta] at hnz ⊢
              by_cases hlt : st.get head < 0 <;> simp [step, SparseTape.toTape, hlt] at hnz ⊢ <;> simp [hnz, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
          | some body =>
            rw [hget] at hrun
            rcases ih (steps + 1) st (head + delta) (body ++ .schedMove (-delta) :: rest) inps out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .dynCall n :: rest, inps⟩ =
                some ⟨st.toTape, head + delta, body ++ .schedMove (-delta) :: rest, inps⟩ := by
              dsimp only [delta] at hnz ⊢
              by_cases hlt : st.get head < 0 <;> simp [step, SparseTape.toTape, hlt] at hnz ⊢ <;> simp [hnz, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
      | schedMove d =>
        simp only [runSmallStepStream.go] at hrun
        rcases ih (steps + 1) st (head + d) rest inps out totalSteps finalHead hrun with
          ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
        exact ⟨c', ⟨m + 1, .tail (by simp [step]) hm⟩, hpend, hout, hhead⟩

/-- Soundness of the executable evaluator on an arbitrary input stream. -/
theorem runSmallStepStream_sound {src : String} {inps : List Int} {out : Int} {limit steps : Nat} {finalHead : Int}
    (h : runSmallStepStream (decode src) inps limit = .halted out steps finalHead) :
    HaltsWithStream src inps out := by
  unfold runSmallStepStream at h
  rcases runSmallStepStream_go_sound (decode src) limit 0 [] 0
    ((getProc? (decode src).procs 0).getD []) inps out steps finalHead h with ⟨c', hsteps, hpend, hout, _⟩
  exact ⟨c', hsteps, hpend, hout⟩

/-- Soundness of the single-input evaluator. -/
theorem runSmallStep_sound {src : String} {inp out : Int} {limit steps : Nat} {finalHead : Int}
    (h : runSmallStep (decode src) inp limit = .halted out steps finalHead) :
    HaltsWith src inp out :=
  runSmallStepStream_sound h

/-- Soundness of the zero-input evaluator (empty input stream). -/
theorem runSmallStepZero_sound {src : String} {out : Int} {limit steps : Nat} {finalHead : Int}
    (h : runSmallStepStream (decode src) [] limit = .halted out steps finalHead) :
    HaltsZero src out :=
  runSmallStepStream_sound h

end Promo
