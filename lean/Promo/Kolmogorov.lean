import Promo.Bounds

namespace Promo.Kolmogorov

/-!
# Certified Kolmogorov Complexity Upper Bounds for Promo v2

This module establishes machine-checked kernel proofs of `K(z) ≤ n` (`KLe z n`):

1. **Direct bounds from Busy Beaver and Selector witnesses**, including:
   - `K(11) ≤ 10` (`>+<@>+++++`), `K(13) ≤ 11` (`>+<@>++++++`)
   - `K(1092) ≤ 15` (`#++#+--<@+>#+++`)
   - `K(2548) ≤ 16` (`+#-#+--#++<+@->+`), `K(3069) ≤ 16` (`++#+#+--#+<+@->+`),
     `K(8188) ≤ 16` (`++#-#+--#++<+@->`), `K(265716) ≤ 16` (`+#+#+--#+++<+@->`)
   - `K(9837) ≤ 17` (`+#--#+--#+++<+@->`), `K(2391483) ≤ 17` (`++#+#+--#<+@->+++`)
   - `K(2^256 - 2) ≤ 18` (`++#+#+#+--#<+@->++`), `K(10000) ≤ 21` (`++++#+--#+++<+@->++++`)
   - `K(ThreeMode.output21) ≤ 21`, `K(ThreeMode.output22) ≤ 22`
2. **Verified universal balanced-Horner encoder** using procedure 1 = `-# +^b`,
   `<>` as a 2-character zero-digit separator, and `@` as a 1-character guard
   separating a trailing negative digit from `+-` (preventing `-+` parsing in Promo v2), proving:
   - `∀ z : Nat, KLe z (bestBalancedLen z)` (valid for *every* natural number `z`)
   - **`∀ z : Nat, z ≤ 10000 → KLe z 26`**
   - **`∀ z : Nat, z ≤ 65535 → KLe z 29`** (certifying the uniform upper bound `29`
     across the entire `0..65535` range of `bounds/kolmogorov.tsv`).
-/

open Promo.Bounds

/-! ## Certified bounds from Busy Beaver witnesses -/

theorem ki_11_le_10 : KiLe 11 10 := exact_10_improved.toKiLe
theorem ki_13_le_11 : KiLe 13 11 := exact_11_improved.toKiLe
theorem ki_21_le_12 : KiLe 21 12 := exact_12.toKiLe
theorem ki_39_le_13 : KiLe 39 13 := exact_13.toKiLe
theorem ki_84_le_14 : KiLe 84 14 := exact_14.toKiLe
theorem ki_273_le_15 : KiLe 273 15 := exact_15_improved.toKiLe
theorem ki_1092_le_15 : KiLe 1092 15 := exact_15_record.toKiLe
theorem ki_1092_le_16 : KiLe 1092 16 := exact_16_improved.toKiLe
theorem ki_21844_le_16 : KiLe 21844 16 := exact_16_intermediate.toKiLe
theorem ki_265716_le_16 : KiLe 265716 16 := exact_16_record.toKiLe
theorem ki_3255_le_17 : KiLe 3255 17 := exact_17_improved.toKiLe
theorem ki_2391483_le_17 : KiLe 2391483 17 := Selector.exact_17_compact.toKiLe
theorem ki_17684_le_18 : KiLe 17684 18 := exact_18_improved.toKiLe
theorem ki_two_pow_256_sub_2_le_18 : KiLe ((2 : Int) ^ 256 - 2) 18 :=
  Selector.exact_18_compact.toKiLe
theorem ki_81905_le_19 : KiLe 81905 19 := exact_19_improved.toKiLe
theorem ki_2391483_le_20 : KiLe 2391483 20 := exact_20.toKiLe
theorem ki_bb21_le_21 : KiLe bb21Target 21 := exact_21.toKiLe
theorem ki_hyper_output20_le_20 : KiLe (Hyper.output20 : Int) 20 := exact_20_record.toKiLe
theorem ki_hyper_output21_le_21 : KiLe (Hyper.output21 : Int) 21 := exact_21_hyper.toKiLe
theorem ki_hyper_output22_le_22 : KiLe (Hyper.output22 : Int) 22 := exact_22_hyper.toKiLe
theorem ki_threeMode_output21_le_21 : KLe (ThreeMode.output21 : Int) 21 := exact_21_record.toKiLe
theorem ki_threeMode_output22_le_22 : KLe (ThreeMode.output22 : Int) 22 := exact_22_record.toKiLe

theorem all_certified_kolmogorov_bounds :
    ∀ entry ∈ certifiedBusyBeaverTable, KiLe entry.2 entry.1 := by
  intro entry hmem
  exact (all_certified_exact_witnesses entry hmem).toKiLe

/-! ## Additional certified Selector witnesses in `0..10000` -/

private theorem selector_one_call (src : String) (a b x : Nat) (len : Nat)
    (hmain : decode src = ⟨Procs.ofNonneg [List.replicate x (.add 1) ++ [.staticCall 1], Selector.body a b]⟩)
    (hlen : progLen src = len) :
    ExactWitness len (Selector.output a b x : Int) := by
  refine ⟨src, hlen, ?_⟩
  unfold HaltsZero HaltsWithStream
  rw [hmain]
  refine ⟨⟨Tape.zero.set 0 (Selector.output a b x : Int), 0, [], []⟩, ?_, rfl, by simp⟩
  change Steps (Procs.ofNonneg [List.replicate x (.add 1) ++ [.staticCall 1], Selector.body a b])
    ⟨Tape.zero, 0, List.replicate x (.add 1) ++ [.staticCall 1], []⟩ _
  apply Steps.trans (Steps.add_ones _ x Tape.zero 0 [.staticCall 1])
  have hrun := Selector.run_zero (List.replicate x (.add 1) ++ [.staticCall 1]) a b x
    (t := Tape.zero.add 0 (x : Int)) (h := 0) (by simp [Tape.zero]) (by simp [Tape.zero]) []
  simpa only [Tape.add_eq_set, Tape.set_set_self] using hrun

private theorem selector_two_calls (src : String) (a b x : Nat) (d : Int) (x2 : Nat) (len : Nat)
    (hbody : List Instr)
    (hmain : decode src = ⟨Procs.ofNonneg [List.replicate x (.add 1) ++ [.staticCall 1] ++ hbody ++ [.staticCall 1], Selector.body a b]⟩)
    (hlen : progLen src = len)
    (hstep : ∀ t : Tape, t 0 = (Selector.output a b x : Int) → t (-1) = 0 →
      Steps (Procs.ofNonneg [List.replicate x (.add 1) ++ [.staticCall 1] ++ hbody ++ [.staticCall 1], Selector.body a b])
        ⟨t, 0, hbody ++ [.staticCall 1], []⟩ ⟨t.add 0 d, 0, [.staticCall 1], []⟩)
    (hx2 : (Selector.output a b x : Int) + d = (x2 : Int)) :
    ExactWitness len (Selector.output a b x2 : Int) := by
  let main := List.replicate x (.add 1) ++ [.staticCall 1] ++ hbody ++ [.staticCall 1]
  let procs := Procs.ofNonneg [main, Selector.body a b]
  refine ⟨src, hlen, ?_⟩
  unfold HaltsZero HaltsWithStream
  rw [hmain]
  refine ⟨⟨Tape.zero.set 0 (Selector.output a b x2 : Int), 0, [], []⟩, ?_, rfl, by simp⟩
  change Steps procs ⟨Tape.zero, 0, main, []⟩ _
  have h1 : Steps procs ⟨Tape.zero, 0, main, []⟩
      ⟨Tape.zero.add 0 (x : Int), 0, .staticCall 1 :: (hbody ++ [.staticCall 1]), []⟩ := by
    simpa only [main, List.append_assoc, List.singleton_append] using
      Steps.add_ones procs x Tape.zero 0 (.staticCall 1 :: (hbody ++ [.staticCall 1])) (inps := [])
  apply Steps.trans h1
  let t1 := (Tape.zero.add 0 (x : Int)).set 0 (Selector.output a b x : Int)
  have h2 := Selector.run_zero main a b x (t := Tape.zero.add 0 (x : Int)) (h := 0)
    (by simp [Tape.zero]) (by simp [Tape.zero]) (hbody ++ [.staticCall 1])
  apply Steps.trans h2
  have h3 := hstep t1 (by simp [t1]) (by simp [t1, Tape.zero])
  apply Steps.trans h3
  have h4 := Selector.run_zero main a b x2 (t := t1.add 0 d) (h := 0)
    (by simp [t1, hx2]) (by simp [t1, Tape.zero]) []
  simpa only [t1, Tape.add_eq_set, Tape.set_set_self] using h4

theorem exact_8188_len16 : ExactWitness 16 8188 := by
  have h := selector_two_calls "++#-#+--#++<+@->" 2 0 2 (-1) 11 16 [.add (-1)]
    (by decide) (by decide)
    (fun t _ _ => Steps.add_step _ 0 (-1) [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 2 0 11 : Int) = 8188 by decide] using h

theorem exact_3069_len16 : ExactWitness 16 3069 := by
  have h := selector_two_calls "++#+#+--#+<+@->+" 1 1 2 1 10 16 [.add 1]
    (by decide) (by decide)
    (fun t _ _ => Steps.add_step _ 0 1 [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 1 1 10 : Int) = 3069 by decide] using h

theorem exact_2548_len16 : ExactWitness 16 2548 := by
  have h := selector_two_calls "+#-#+--#++<+@->+" 2 1 1 (-1) 6 16 [.add (-1)]
    (by decide) (by decide)
    (fun t _ _ => Steps.add_step _ 0 (-1) [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 2 1 6 : Int) = 2548 by decide] using h

theorem exact_9837_len17 : ExactWitness 17 9837 := by
  have h := selector_two_calls "+#--#+--#+++<+@->" 3 0 1 (-2) 7 17 [.add (-1), .add (-1)]
    (by decide) (by decide)
    (fun t _ _ => by simpa using Steps.sub_ones _ 2 t 0 [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 3 0 7 : Int) = 9837 by decide] using h

theorem exact_10000_len21 : ExactWitness 21 10000 := by
  have h := selector_one_call "++++#+--#+++<+@->++++" 3 4 4 21 (by decide) (by decide)
  simpa only [show (Selector.output 3 4 4 : Int) = 10000 by decide] using h

theorem ki_2548_le_16  : KiLe 2548 16  := exact_2548_len16.toKiLe
theorem ki_3069_le_16  : KiLe 3069 16  := exact_3069_len16.toKiLe
theorem ki_8188_le_16  : KiLe 8188 16  := exact_8188_len16.toKiLe
theorem ki_9837_le_17  : KiLe 9837 17  := exact_9837_len17.toKiLe
theorem ki_10000_le_21 : KiLe 10000 21 := exact_10000_len21.toKiLe

/-! ## Verified Balanced-Horner Encoder for Arbitrary `z : Nat` -/

/-- A balanced signed digit step in base `b`:
    - `zero`: multiply by `b` (followed by `<>` if non-final, to prevent merging with next `#`)
    - `pos d` (`d ≥ 1`): multiply by `b` and add `d`
    - `neg d` (`d ≥ 1`): multiply by `b` and subtract `d` -/
inductive HornerDigit where
  | zero
  | pos (d : Nat)
  | neg (d : Nat)
  deriving DecidableEq, Repr

namespace HornerDigit

def syms (isLast : Bool) : HornerDigit → List Symbol
  | .zero  => if isLast then [.hash] else [.hash, .left, .right]
  | .pos d => .hash :: List.replicate d .plus
  | .neg d => if isLast then .hash :: List.replicate d .minus ++ [.atSign]
              else .hash :: List.replicate d .minus

def instrs (isLast : Bool) : HornerDigit → Body
  | .zero  => if isLast then [.staticCall 1] else [.staticCall 1, .move (-1), .move 1]
  | .pos d => .staticCall 1 :: List.replicate d (.add 1)
  | .neg d => if isLast then .staticCall 1 :: List.replicate d (.add (-1)) ++ [.dynCall 1]
              else .staticCall 1 :: List.replicate d (.add (-1))

def len (isLast : Bool) : HornerDigit → Nat
  | .zero  => if isLast then 1 else 3
  | .pos d => 1 + d
  | .neg d => if isLast then 2 + d else 1 + d

@[simp] theorem syms_length (isLast : Bool) (d : HornerDigit) :
    (d.syms isLast).length = d.len isLast := by
  cases d <;> cases isLast <;> simp [syms, len] <;> omega

end HornerDigit

/-- Emit the symbol list for a sequence of Horner digits after the initial `+^init`. -/
def emitDigits : List HornerDigit → List Symbol
  | [] => []
  | [d] => d.syms true
  | d :: rest => d.syms false ++ emitDigits rest

/-- Emit the instruction list for a sequence of Horner digits. -/
def instrsDigits : List HornerDigit → Body
  | [] => []
  | [d] => d.instrs true
  | d :: rest => d.instrs false ++ instrsDigits rest

/-- Exact length of `emitDigits ds`. -/
def digitsLen : List HornerDigit → Nat
  | [] => 0
  | [d] => d.len true
  | d :: rest => d.len false + digitsLen rest

theorem emitDigits_length (ds : List HornerDigit) : (emitDigits ds).length = digitsLen ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    cases rest with
    | nil => simp [emitDigits, digitsLen]
    | cons d2 rest2 =>
      simp only [emitDigits, digitsLen, List.length_append, HornerDigit.syms_length]
      rw [ih]

/-- Evaluate a Horner program `(init, ds)` in base `b`, ensuring every intermediate value is ≥ 0. -/
def evalDigits (b : Nat) (acc : Nat) : List HornerDigit → Option Nat
  | [] => some acc
  | .zero :: rest => evalDigits b (b * acc) rest
  | .pos d :: rest => evalDigits b (b * acc + d) rest
  | .neg d :: rest =>
    if d ≤ b * acc then evalDigits b (b * acc - d) rest else none

/-- Full symbol sequence of a balanced-Horner program:
    `+^init ++ emitDigits ds ++ +- ++ -# ++ +^b`. -/
def hornerSyms (b init : Nat) (ds : List HornerDigit) : List Symbol :=
  List.replicate init .plus ++ emitDigits ds ++
    [.plus, .minus, .minus, .hash] ++ List.replicate b .plus

theorem hornerSyms_length (b init : Nat) (ds : List HornerDigit) :
    (hornerSyms b init ds).length = init + digitsLen ds + 4 + b := by
  simp only [hornerSyms, List.length_append, List.length_replicate, emitDigits_length,
    List.length_cons, List.length_nil]

/-- Every digit in `ds` is well-formed (`pos d` and `neg d` have `d ≥ 1`). -/
def digitsValid : List HornerDigit → Prop
  | [] => True
  | .zero :: rest => digitsValid rest
  | .pos d :: rest => 1 ≤ d ∧ digitsValid rest
  | .neg d :: rest => 1 ≤ d ∧ digitsValid rest

/-! ### Decoding lemmas for `hornerSyms` -/

private theorem splitParts_cons_safe (s : Symbol) (rest : List Symbol)
    (h1 : s = .plus → ∀ r, rest ≠ .minus :: r)
    (h2 : s = .minus → ∀ r, rest ≠ .plus :: r)
    (hd : List Symbol) (tl : List (Bool × List Symbol)) (h : splitParts rest = (hd, tl)) :
    splitParts (s :: rest) = (s :: hd, tl) := by
  cases rest with
  | nil =>
    simp only [splitParts] at h
    injection h with hhd htl
    subst hhd; subst htl
    cases s <;> rfl
  | cons s2 r =>
    cases s with
    | plus =>
      cases s2 with
      | minus => exact absurd rfl (h1 rfl r)
      | plus => simp only [splitParts, h]
      | left | right | hash | atSign =>
        simp only [splitParts] at h ⊢
        injection h with hhd htl
        rw [hhd, htl]
    | minus =>
      cases s2 with
      | plus => exact absurd rfl (h2 rfl r)
      | minus => simp only [splitParts, h]
      | left | right | hash | atSign =>
        simp only [splitParts] at h ⊢
        injection h with hhd htl
        rw [hhd, htl]
    | left | right | hash | atSign =>
      simp only [splitParts, h]

private theorem splitParts_replicate_plus (k : Nat) (tail : List Symbol)
    (hnd : ∀ r, tail ≠ .minus :: r)
    (hd : List Symbol) (tl : List (Bool × List Symbol)) (htail : splitParts tail = (hd, tl)) :
    splitParts (List.replicate k .plus ++ tail) = (List.replicate k .plus ++ hd, tl) := by
  induction k with
  | zero => simpa using htail
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply splitParts_cons_safe .plus
    · intro _ r hr
      cases j with
      | zero => exact hnd r (by simpa using hr)
      | succ m => simp [List.replicate_succ] at hr
    · intro h; cases h
    · exact ih

private theorem splitParts_replicate_minus (k : Nat) (tail : List Symbol)
    (hnd : ∀ r, tail ≠ .plus :: r)
    (hd : List Symbol) (tl : List (Bool × List Symbol)) (htail : splitParts tail = (hd, tl)) :
    splitParts (List.replicate k .minus ++ tail) = (List.replicate k .minus ++ hd, tl) := by
  induction k with
  | zero => simpa using htail
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply splitParts_cons_safe .minus
    · intro h; cases h
    · intro _ r hr
      cases j with
      | zero => exact hnd r (by simpa using hr)
      | succ m => simp [List.replicate_succ] at hr
    · exact ih

private theorem splitParts_proc1 (b : Nat) :
    splitParts (.minus :: .hash :: List.replicate b .plus) =
      (.minus :: .hash :: List.replicate b .plus, []) := by
  have h1 : splitParts (List.replicate b .plus) = (List.replicate b .plus, []) := by
    have h := splitParts_replicate_plus b [] (by intro r hr; cases hr) [] [] rfl
    simpa using h
  have h2 := splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _ h1
  exact splitParts_cons_safe .minus _ (by intro h; cases h) (by intro _ r hr; cases hr) _ _ h2

private theorem splitParts_sep_proc1 (b : Nat) :
    splitParts (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus) =
      ([], [(true, .minus :: .hash :: List.replicate b .plus)]) := by
  change (let p := splitParts (.minus :: .hash :: List.replicate b .plus); ([], (true, p.1) :: p.2)) =
    ([], [(true, .minus :: .hash :: List.replicate b .plus)])
  rw [splitParts_proc1]

private theorem splitParts_emitDigits (ds : List HornerDigit) (b : Nat) :
    splitParts (emitDigits ds ++ (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) =
      (emitDigits ds, [(true, .minus :: .hash :: List.replicate b .plus)]) := by
  induction ds with
  | nil =>
    exact splitParts_sep_proc1 b
  | cons d rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero =>
        exact splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _
          (splitParts_sep_proc1 b)
      | pos k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append]
        have h := splitParts_replicate_plus k _ (by intro r hr; cases hr) []
          [(true, .minus :: .hash :: List.replicate b .plus)] (splitParts_sep_proc1 b)
        simp only [List.append_nil] at h
        exact splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _ h
      | neg k =>
        simp only [emitDigits, HornerDigit.syms, ↓reduceIte, List.cons_append, List.append_assoc,
          List.nil_append]
        have h1 := splitParts_cons_safe .atSign _ (by intro h; cases h) (by intro h; cases h) _ _
          (splitParts_sep_proc1 b)
        have h2 := splitParts_replicate_minus k _ (by intro r hr; cases hr) _ _ h1
        exact splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _ h2
    | cons d2 rest2 =>
      have hstart : ∃ tl, emitDigits (d2 :: rest2) = .hash :: tl := by
        cases rest2 with
        | nil => cases d2 <;> exact ⟨_, rfl⟩
        | cons _ _ => cases d2 <;> exact ⟨_, rfl⟩
      rcases hstart with ⟨tl, htl⟩
      cases d with
      | zero =>
        simp only [emitDigits, HornerDigit.syms, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        have h1 := splitParts_cons_safe .right _ (by intro h; cases h) (by intro h; cases h) _ _ ih
        have h2 := splitParts_cons_safe .left _ (by intro h; cases h) (by intro h; cases h) _ _ h1
        exact splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _ h2
      | pos k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append, List.append_assoc]
        have hnd : ∀ r, (emitDigits (d2 :: rest2) ++
            (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) ≠ .minus :: r := by
          intro r hr
          rw [htl] at hr
          cases hr
        have h := splitParts_replicate_plus k _ hnd _ _ ih
        exact splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _ h
      | neg k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append, List.append_assoc]
        have hnd : ∀ r, (emitDigits (d2 :: rest2) ++
            (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) ≠ .plus :: r := by
          intro r hr
          rw [htl] at hr
          cases hr
        have h := splitParts_replicate_minus k _ hnd _ _ ih
        exact splitParts_cons_safe .hash _ (by intro h; cases h) (by intro h; cases h) _ _ h

private theorem splitBodies_hornerSyms (b init : Nat) (ds : List HornerDigit) :
    splitBodies (hornerSyms b init ds) =
      ([List.replicate init .plus ++ emitDigits ds, .minus :: .hash :: List.replicate b .plus], []) := by
  unfold hornerSyms splitBodies
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnd : ∀ r, (emitDigits ds ++
      (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) ≠ .minus :: r := by
    intro r hr
    cases ds with
    | nil => cases hr
    | cons d rest =>
      cases rest with
      | nil => cases d <;> cases hr
      | cons _ _ => cases d <;> cases hr
  have hp := splitParts_replicate_plus init _ hnd _ _ (splitParts_emitDigits ds b)
  rw [hp]
  rfl

private theorem parseBody_replicate_plus (k : Nat) (tail : List Symbol) :
    parseBody (List.replicate k .plus ++ tail) = List.replicate k (.add 1) ++ parseBody tail := by
  induction k with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

private theorem parseBody_replicate_minus (k : Nat) (tail : List Symbol) :
    parseBody (List.replicate k .minus ++ tail) = List.replicate k (.add (-1)) ++ parseBody tail := by
  induction k with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

private theorem parseBody_hash_plus (k : Nat) (hk : 1 ≤ k) (tail : List Symbol) :
    parseBody (.hash :: List.replicate k .plus ++ tail) =
      .staticCall 1 :: List.replicate k (.add 1) ++ parseBody tail := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, List.cons_append]
    change .staticCall 1 :: .add 1 :: parseBody (List.replicate m .plus ++ tail) =
      .staticCall 1 :: .add 1 :: (List.replicate m (.add 1) ++ parseBody tail)
    rw [parseBody_replicate_plus]

private theorem parseBody_hash_minus (k : Nat) (hk : 1 ≤ k) (tail : List Symbol) :
    parseBody (.hash :: List.replicate k .minus ++ tail) =
      .staticCall 1 :: List.replicate k (.add (-1)) ++ parseBody tail := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, List.cons_append]
    change .staticCall 1 :: .add (-1) :: parseBody (List.replicate m .minus ++ tail) =
      .staticCall 1 :: .add (-1) :: (List.replicate m (.add (-1)) ++ parseBody tail)
    rw [parseBody_replicate_minus]

private theorem parseBody_emitDigits (ds : List HornerDigit) (hv : digitsValid ds) :
    parseBody (emitDigits ds) = instrsDigits ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero => rfl
      | pos k =>
        simpa [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs] using
          parseBody_hash_plus k hv.1 []
      | neg k =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs, ↓reduceIte,
          List.cons_append]
        have h := parseBody_hash_minus k hv.1 [.atSign]
        simp only [List.cons_append] at h
        rw [h]
        rfl
    | cons d2 rest2 =>
      have hstart : ∃ tl, emitDigits (d2 :: rest2) = .hash :: tl := by
        cases rest2 with
        | nil => cases d2 <;> exact ⟨_, rfl⟩
        | cons _ _ => cases d2 <;> exact ⟨_, rfl⟩
      rcases hstart with ⟨tl, htl⟩
      cases d with
      | zero =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        rw [htl]
        change .staticCall 1 :: .move (-1) :: .move 1 :: parseBody (.hash :: tl) =
          .staticCall 1 :: .move (-1) :: .move 1 :: instrsDigits (d2 :: rest2)
        rw [← htl, ih hv]
      | pos k =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs, List.cons_append]
        have h := parseBody_hash_plus k hv.1 (emitDigits (d2 :: rest2))
        simp only [List.cons_append] at h
        rw [h, ih hv.2]
      | neg k =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs,
          Bool.false_eq_true, ↓reduceIte, List.cons_append]
        have h := parseBody_hash_minus k hv.1 (emitDigits (d2 :: rest2))
        simp only [List.cons_append] at h
        rw [h, ih hv.2]

private theorem parseBody_proc1 (b : Nat) (hb : 1 ≤ b) :
    parseBody (.minus :: .hash :: List.replicate b .plus) =
      .add (-1) :: .staticCall 1 :: List.replicate b (.add 1) := by
  have h := parseBody_hash_plus b hb []
  simp only [List.append_nil, parseBody_nil] at h
  change .add (-1) :: parseBody (.hash :: List.replicate b .plus) = _
  rw [h]

/-! ### Execution correctness of `hornerSyms` -/

private theorem exec_instrsDigits {procs : Procs} {b : Nat}
    (hp1 : getProc? procs 1 = some (.add (-1) :: .staticCall 1 :: List.replicate b (.add 1)))
    (ds : List HornerDigit) (acc out : Nat) (t : Tape) (hacc : t 0 = (acc : Int)) (h1 : t 1 = 0)
    (heval : evalDigits b acc ds = some out) :
    ∃ t' : Tape, Steps procs ⟨t, 0, instrsDigits ds, []⟩ ⟨t', 0, [], []⟩ ∧ t' 0 = (out : Int) := by
  induction ds generalizing acc t with
  | nil =>
    simp [evalDigits] at heval
    subst heval
    exact ⟨t, Steps.refl _ _, hacc⟩
  | cons d rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero =>
        simp [evalDigits] at heval
        subst heval
        refine ⟨t.set 0 ((b * acc : Nat) : Int), ?_, by simp⟩
        exact Steps.mul_proc_spec hp1 acc t 0 hacc [] (inps := [])
      | pos k =>
        simp [evalDigits] at heval
        subst heval
        dsimp only [instrsDigits, HornerDigit.instrs]
        have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc (List.replicate k (.add 1)) (inps := [])
        have s2 := Steps.add_ones procs k (t.set 0 ((b * acc : Nat) : Int)) 0 [] (inps := [])
        simp only [List.append_nil] at s2
        refine ⟨(t.set 0 ((b * acc : Nat) : Int)).add 0 (k : Int), s1.trans s2, by simp⟩
      | neg k =>
        simp only [evalDigits] at heval
        split at heval
        · rename_i hle
          injection heval with heq
          subst heq
          dsimp only [instrsDigits, HornerDigit.instrs, ↓reduceIte, List.cons_append]
          have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc (List.replicate k (.add (-1)) ++ [.dynCall 1]) (inps := [])
          have s2 := Steps.sub_ones procs k (t.set 0 ((b * acc : Nat) : Int)) 0 [.dynCall 1] (inps := [])
          let tfin := (t.set 0 ((b * acc : Nat) : Int)).add 0 (-(k : Int))
          have htfin0 : tfin 0 = ((b * acc - k : Nat) : Int) := by
            simp only [tfin, Tape.add_self, Tape.set_self]
            omega
          have htfin1 : tfin 1 = 0 := by
            simp [tfin, h1]
          have s3 := Steps.dynCall_skip_zero (procs := procs) tfin 0 1 [] (inps := [])
            (by omega) (by simpa using htfin1)
          have s4 := Steps.schedMove_step (procs := procs) tfin 1 (-1) [] (inps := [])
          refine ⟨tfin, s1.trans (s2.trans (s3.trans s4)), htfin0⟩
        · contradiction
    | cons d2 rest2 =>
      cases d with
      | zero =>
        simp only [evalDigits] at heval
        dsimp only [instrsDigits, HornerDigit.instrs, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc
          (.move (-1) :: .move 1 :: instrsDigits (d2 :: rest2)) (inps := [])
        let t1 := t.set 0 ((b * acc : Nat) : Int)
        have s2 : Steps procs ⟨t1, 0, .move (-1) :: .move 1 :: instrsDigits (d2 :: rest2), []⟩
            ⟨t1, 0, instrsDigits (d2 :: rest2), []⟩ := by
          apply Steps.trans (Steps.move_step t1 0 (-1) _)
          have sm := Steps.move_step (procs := procs) t1 (0 + (-1)) 1 (instrsDigits (d2 :: rest2)) (inps := [])
          have h0 : (0 : Int) + (-1) + 1 = 0 := by omega
          rw [h0] at sm
          exact sm
        rcases ih (b * acc) t1 (by simp [t1]) (by simp [t1, h1]) heval with ⟨t', hsteps, hout⟩
        exact ⟨t', s1.trans (s2.trans hsteps), hout⟩
      | pos k =>
        simp only [evalDigits] at heval
        dsimp only [instrsDigits, HornerDigit.instrs, List.cons_append]
        have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc
          (List.replicate k (.add 1) ++ instrsDigits (d2 :: rest2)) (inps := [])
        let t1 := t.set 0 ((b * acc : Nat) : Int)
        have s2 := Steps.add_ones procs k t1 0 (instrsDigits (d2 :: rest2)) (inps := [])
        let t2 := t1.add 0 (k : Int)
        rcases ih (b * acc + k) t2 (by simp [t2, t1]) (by simp [t2, t1, h1]) heval with ⟨t', hsteps, hout⟩
        exact ⟨t', s1.trans (s2.trans hsteps), hout⟩
      | neg k =>
        simp only [evalDigits] at heval
        split at heval
        · rename_i hle
          dsimp only [instrsDigits, HornerDigit.instrs, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc
            (List.replicate k (.add (-1)) ++ instrsDigits (d2 :: rest2)) (inps := [])
          let t1 := t.set 0 ((b * acc : Nat) : Int)
          have s2 := Steps.sub_ones procs k t1 0 (instrsDigits (d2 :: rest2)) (inps := [])
          let t2 := t1.add 0 (-(k : Int))
          have ht2 : t2 0 = ((b * acc - k : Nat) : Int) := by
            simp only [t2, t1, Tape.add_self, Tape.set_self]
            omega
          rcases ih (b * acc - k) t2 ht2 (by simp [t2, t1, h1]) heval with ⟨t', hsteps, hout⟩
          exact ⟨t', s1.trans (s2.trans hsteps), hout⟩
        · contradiction

/-- Master verification theorem for balanced-Horner programs:
    Any valid `(b, init, ds)` with `1 ≤ b`, `1 ≤ init`, and `evalDigits b init ds = some z`
    yields an exact Promo v2 witness of length `init + digitsLen ds + 4 + b` returning `z`. -/
theorem horner_exact_witness (b init z : Nat) (ds : List HornerDigit)
    (hb : 1 ≤ b) (_hinit : 1 ≤ init) (hv : digitsValid ds)
    (heval : evalDigits b init ds = some z) :
    ExactWitness (init + digitsLen ds + 4 + b) (z : Int) := by
  let syms := hornerSyms b init ds
  let src := renderSymbols syms
  have hfilt : filterSymbols src = syms := filterSymbols_renderSymbols syms
  have hsplit : splitBodies syms =
      ([List.replicate init .plus ++ emitDigits ds, .minus :: .hash :: List.replicate b .plus], []) :=
    splitBodies_hornerSyms b init ds
  have hp0 : parseBody (List.replicate init .plus ++ emitDigits ds) =
      List.replicate init (.add 1) ++ instrsDigits ds := by
    rw [parseBody_replicate_plus, parseBody_emitDigits ds hv]
  have hp1 : parseBody (.minus :: .hash :: List.replicate b .plus) =
      .add (-1) :: .staticCall 1 :: List.replicate b (.add 1) :=
    parseBody_proc1 b hb
  let body0 : Body := List.replicate init (.add 1) ++ instrsDigits ds
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate b (.add 1)
  have hdec : decode src = ⟨Procs.ofNonneg [body0, body1]⟩ := by
    unfold decode decodeSymbols Procs.ofNonneg
    rw [hfilt, hsplit]
    simp [hp0, hp1, body0, body1]
  refine ⟨src, ?_, haltsWith_of_decode hdec ?_⟩
  · unfold progLen
    rw [hfilt]
    exact hornerSyms_length b init ds
  · unfold initConfig getProc? Procs.ofNonneg
    simp only [List.getElem?_cons_zero, Option.getD_some]
    have s1 := Steps.add_ones (Procs.ofNonneg [body0, body1]) init Tape.zero 0 (instrsDigits ds) (inps := [])
    have hproc1 : getProc? (Procs.ofNonneg [body0, body1]) 1 = some body1 := rfl
    rcases exec_instrsDigits hproc1 ds init z (Tape.zero.add 0 (init : Int))
      (by simp [Tape.zero]) (by simp [Tape.zero]) heval with ⟨t', s2, hout⟩
    exact ⟨⟨t', 0, [], []⟩, s1.trans s2, rfl, hout⟩

/-! ## Structurally Recursive Balanced-Horner Generator (fast in kernel!) -/

/-- Fuel-bounded structurally recursive balanced base-`b` decomposition.
    Uses threshold `b + 1` on the least-significant (final) digit to account for
    the 1-symbol `@` guard required before `+-` when the final digit is negative. -/
def balancedDecompGo (b : Nat) : Nat → Nat → List HornerDigit → Nat × List HornerDigit
  | 0, x, acc => (x, acc)
  | fuel + 1, x, acc =>
    if 2 ≤ b && b / 2 + 1 < x then
      let rem := x % b
      let thresh := if acc.isEmpty then b + 1 else b
      if 2 * rem ≤ thresh then
        if rem = 0 then
          balancedDecompGo b fuel (x / b) (.zero :: acc)
        else
          balancedDecompGo b fuel (x / b) (.pos rem :: acc)
      else
        balancedDecompGo b fuel (x / b + 1) (.neg (b - rem) :: acc)
    else
      (x, acc)

/-- Balanced base-`b` decomposition with fuel `n` (always terminates before fuel runs out,
    and reduces fast in the kernel since recursion stops after `O(log_b n)` steps). -/
def balancedDecomp (b n : Nat) : Nat × List HornerDigit :=
  balancedDecompGo b n n []

theorem balancedDecompGo_spec (b : Nat) (hb : 2 ≤ b) :
    ∀ (fuel x : Nat) (acc : List HornerDigit) (out : Nat),
      1 ≤ x → digitsValid acc → evalDigits b x acc = some out →
      let res := balancedDecompGo b fuel x acc
      1 ≤ res.1 ∧ digitsValid res.2 ∧ evalDigits b res.1 res.2 = some out := by
  intro fuel
  induction fuel with
  | zero =>
    intro x acc out hx hacc heval
    exact ⟨hx, hacc, heval⟩
  | succ f ih =>
    intro x acc out hx hacc heval
    dsimp only [balancedDecompGo]
    split
    · rename_i hcondb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcondb
      by_cases hle : 2 * (x % b) ≤ (if acc.isEmpty then b + 1 else b)
      · rw [if_pos hle]
        have hth : (if acc.isEmpty then b + 1 else b) ≤ b + 1 := by split <;> omega
        have hbx : b ≤ x := by
          apply Nat.le_of_not_lt
          intro hlt
          have hmod : x % b = x := Nat.mod_eq_of_lt hlt
          omega
        have hdivpos : 1 ≤ x / b := Nat.div_pos hbx (by omega)
        by_cases hrem0 : x % b = 0
        · rw [if_pos hrem0]
          have heq : b * (x / b) = x := by
            have := Nat.div_add_mod x b
            omega
          exact ih (x / b) (.zero :: acc) out hdivpos hacc (by simp [evalDigits, heq, heval])
        · rw [if_neg hrem0]
          have hrempos : 1 ≤ x % b := by omega
          have heq : b * (x / b) + x % b = x := Nat.div_add_mod x b
          exact ih (x / b) (.pos (x % b) :: acc) out hdivpos ⟨hrempos, hacc⟩
            (by simp [evalDigits, heq, heval])
      · rw [if_neg hle]
        have hrem_lt : x % b < b := Nat.mod_lt x (by omega)
        have hdpos : 1 ≤ b - x % b := by omega
        have hmul1 : b * (x / b + 1) = b * (x / b) + b := by
          rw [Nat.mul_add, Nat.mul_one]
        have hdm : b * (x / b) + x % b = x := Nat.div_add_mod x b
        have hle_sub : b - x % b ≤ b * (x / b + 1) := by
          rw [hmul1]
          omega
        have heq : b * (x / b + 1) - (b - x % b) = x := by
          rw [hmul1]
          omega
        exact ih (x / b + 1) (.neg (b - x % b) :: acc) out (Nat.succ_pos _) ⟨hdpos, hacc⟩
          (by simp [evalDigits, hle_sub, heq, heval])
    · exact ⟨hx, hacc, heval⟩

theorem balancedDecomp_kiLe (b n : Nat) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    let res := balancedDecomp b n
    KiLe (n : Int) (res.1 + digitsLen res.2 + 4 + b) := by
  dsimp only [balancedDecomp]
  have ⟨hinit, hv, heval⟩ := balancedDecompGo_spec b hb n n [] n hn trivial rfl
  exact (horner_exact_witness b (balancedDecompGo b n n []).1 n
    (balancedDecompGo b n n []).2 (by omega) hinit hv heval).toKiLe

/-- Length achieved by balanced base-`b` Horner encoding of `n` (valid for `b ≥ 2`, `n ≥ 1`). -/
def balancedLen (b n : Nat) : Nat :=
  let res := balancedDecomp b n
  res.1 + digitsLen res.2 + 4 + b

/-- Best verified upper bound across unary `+^n` and balanced bases `b ∈ {2..9}`. -/
def bestBalancedLen (n : Nat) : Nat :=
  if n = 0 then 0
  else
    [2, 3, 4, 5, 6, 7, 8, 9].foldl (fun acc b => min acc (balancedLen b n)) n

/-- Helper: `KiLe` is monotone in the length bound. -/
theorem kiLe_mono {z : Int} {n m : Nat} (hle : n ≤ m) (h : KiLe z n) : KiLe z m := by
  rcases h with ⟨src, hl, hh⟩
  exact ⟨src, Nat.le_trans hl hle, hh⟩

/-- Unary `+^n` certifies `K(n) ≤ n` for every `n : Nat`. -/
theorem unary_kiLe (n : Nat) : KiLe (n : Int) n := by
  have hfilt : ∀ k, filterSymbols (String.ofList (List.replicate k '+')) =
                    List.replicate k Symbol.plus := by
    intro k
    unfold filterSymbols
    rw [String.toList_ofList]
    induction k with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, Symbol.ofChar?, ih]
  have hsplit : ∀ k, splitBodies (List.replicate k Symbol.plus) =
                     ([List.replicate k Symbol.plus], []) := by
    intro k
    have hp : splitParts (List.replicate k Symbol.plus) = (List.replicate k Symbol.plus, []) := by
      induction k with
      | zero => rfl
      | succ j ih =>
        cases j with
        | zero => rfl
        | succ m =>
          simp only [List.replicate_succ, splitParts] at ih ⊢
          rw [ih]
    unfold splitBodies
    rw [hp]
    rfl
  have hparse : ∀ k, parseBody (List.replicate k Symbol.plus) = List.replicate k (.add 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih]
  refine ⟨String.ofList (List.replicate n '+'), ?_, ?_⟩
  · unfold progLen
    rw [hfilt n, List.length_replicate]
    exact Nat.le_refl n
  · unfold HaltsZero HaltsWithStream decode decodeSymbols initConfig getProc?
    rw [hfilt n, hsplit n]
    simp only [List.map_cons, List.map_nil, hparse n, List.getElem?_cons_zero, Option.getD_some]
    refine ⟨⟨Tape.zero.add 0 (n : Int), 0, [], []⟩, ?_, rfl, ?_⟩
    · simpa [Procs.ofNonneg] using Steps.add_ones (Procs.ofNonneg [List.replicate n (.add 1)]) n Tape.zero 0 [] (inps := [])
    · simp [Tape.zero]

/-- Universal constructive Kolmogorov upper bound: for EVERY `n : Nat`,
    `Kᵢ(n) ≤ bestBalancedLen n`. -/
theorem bestBalancedLen_kiLe (n : Nat) : KiLe (n : Int) (bestBalancedLen n) := by
  unfold bestBalancedLen
  split
  · rename_i h0
    subst h0
    exact exact_0.toKiLe
  · rename_i hne
    have hn : 1 ≤ n := by omega
    have hstep : ∀ (bs : List Nat) (acc : Nat),
        (∀ b ∈ bs, 2 ≤ b) → KiLe (n : Int) acc →
        KiLe (n : Int) (bs.foldl (fun a b => min a (balancedLen b n)) acc) := by
      intro bs
      induction bs with
      | nil => intro acc _ hacc; exact hacc
      | cons b rest ih =>
        intro acc hge hacc
        simp only [List.foldl_cons]
        apply ih
        · intro b' hb'
          exact hge b' (List.mem_cons_of_mem b hb')
        · by_cases hle : acc ≤ balancedLen b n
          · rw [Nat.min_eq_left hle]; exact hacc
          · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
            exact balancedDecomp_kiLe b n (hge b (List.mem_cons_self ..)) hn
    apply hstep [2, 3, 4, 5, 6, 7, 8, 9] n
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · exact unary_kiLe n

/-- Direct-length tail-recursive accumulator matching `balancedDecompGo` without allocating lists. -/
def balancedLenFastGo (b : Nat) : Nat → Nat → Nat → Bool → Nat
  | 0, x, cost, _ => x + cost
  | fuel + 1, x, cost, isFirst =>
    if 2 ≤ b && b / 2 + 1 < x then
      let rem := x % b
      let thresh := if isFirst then b + 1 else b
      if 2 * rem ≤ thresh then
        if rem = 0 then
          balancedLenFastGo b fuel (x / b) (cost + if isFirst then 1 else 3) false
        else
          balancedLenFastGo b fuel (x / b) (cost + 1 + rem) false
      else
        balancedLenFastGo b fuel (x / b + 1) (cost + (if isFirst then 2 else 1) + (b - rem)) false
    else
      x + cost

private theorem digitsLen_cons (d : HornerDigit) (acc : List HornerDigit) :
    digitsLen (d :: acc) = d.len acc.isEmpty + digitsLen acc := by
  cases acc <;> simp [digitsLen]

private theorem balancedLenFastGo_eq (b fuel x : Nat) (acc : List HornerDigit) :
    balancedLenFastGo b fuel x (digitsLen acc) acc.isEmpty =
      (balancedDecompGo b fuel x acc).1 + digitsLen (balancedDecompGo b fuel x acc).2 := by
  induction fuel generalizing x acc with
  | zero => rfl
  | succ f ih =>
    unfold balancedLenFastGo balancedDecompGo
    by_cases hcond : (2 ≤ b && b / 2 + 1 < x) = true
    · simp only [hcond, ↓reduceIte]
      cases acc with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        by_cases hle : 2 * (x % b) ≤ b + 1
        · simp only [hle, ↓reduceIte]
          by_cases h0 : x % b = 0
          · simp only [h0, ↓reduceIte]
            have h := ih (x / b) [.zero]
            simpa [digitsLen, HornerDigit.len] using h
          · simp only [h0, ↓reduceIte]
            have h := ih (x / b) [.pos (x % b)]
            simpa [digitsLen, HornerDigit.len] using h
        · simp only [hle, ↓reduceIte]
          have h := ih (x / b + 1) [.neg (b - x % b)]
          simpa [digitsLen, HornerDigit.len] using h
      | cons d rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : 2 * (x % b) ≤ b
        · simp only [hle, ↓reduceIte]
          by_cases h0 : x % b = 0
          · simp only [h0, ↓reduceIte]
            have h := ih (x / b) (.zero :: d :: rest)
            rw [digitsLen_cons] at h
            have ha : digitsLen (d :: rest) + 3 = 3 + digitsLen (d :: rest) := by omega
            simpa only [HornerDigit.len, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ha] using h
          · simp only [h0, ↓reduceIte]
            have h := ih (x / b) (.pos (x % b) :: d :: rest)
            rw [digitsLen_cons] at h
            have ha : digitsLen (d :: rest) + 1 + x % b = 1 + x % b + digitsLen (d :: rest) := by omega
            simpa only [HornerDigit.len, List.isEmpty_cons, ha] using h
        · simp only [hle, ↓reduceIte]
          have h := ih (x / b + 1) (.neg (b - x % b) :: d :: rest)
          rw [digitsLen_cons] at h
          have ha : digitsLen (d :: rest) + 1 + (b - x % b) = 1 + (b - x % b) + digitsLen (d :: rest) := by omega
          simpa only [HornerDigit.len, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ha] using h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Fast balanced-fuel length check without list allocation. -/
def balancedLenFast (b fuel n : Nat) : Nat :=
  balancedLenFastGo b fuel n 0 true + 4 + b

theorem balancedLenFast_kiLe (b fuel n : Nat) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    KiLe (n : Int) (balancedLenFast b fuel n) := by
  unfold balancedLenFast
  have hEq := balancedLenFastGo_eq b fuel n []
  simp only [digitsLen, List.isEmpty_nil] at hEq
  rw [hEq]
  have ⟨hinit, hv, heval⟩ := balancedDecompGo_spec b hb fuel n [] n hn trivial rfl
  exact (horner_exact_witness b (balancedDecompGo b fuel n []).1 n
    (balancedDecompGo b fuel n []).2 (by omega) hinit hv heval).toKiLe

theorem k_8318_le_26 : KLe 8318 26 :=
  (horner_exact_witness 4 2 8318 [.zero, .pos 1, .neg 2, .zero, .neg 1, .pos 2]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

/-- Six explicit balanced-Horner witnesses of length ≤ 29 covering six of the seven integers
    in `0..65535` where greedy `balancedLenFast` over bases `3..10` outputs 30. -/
theorem k_51313_le_29 : KLe 51313 29 :=
  kiLe_mono (by decide)
    (horner_exact_witness 4 3 51313 [.pos 1, .neg 2, .pos 1, .neg 2, .neg 1, .zero, .pos 1]
      (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem k_55178_le_29 : KLe 55178 29 :=
  kiLe_mono (by decide)
    (horner_exact_witness 6 1 55178 [.pos 1, .pos 1, .neg 2, .neg 3, .neg 2, .pos 2]
      (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem k_55199_le_29 : KLe 55199 29 :=
  kiLe_mono (by decide)
    (horner_exact_witness 6 1 55199 [.pos 1, .pos 1, .neg 2, .neg 3, .pos 2, .neg 1]
      (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem k_57118_le_29 : KLe 57118 29 :=
  (horner_exact_witness 4 3 57118 [.pos 2, .zero, .neg 1, .pos 1, .neg 2, .neg 1, .pos 2]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem k_57759_le_29 : KLe 57759 29 :=
  (horner_exact_witness 3 2 57759 [.pos 2, .pos 2, .pos 1, .pos 1, .neg 1, .zero, .pos 1, .neg 1, .zero]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem k_64678_le_29 : KLe 64678 29 :=
  (horner_exact_witness 4 1 64678 [.zero, .zero, .neg 1, .pos 1, .neg 1, .neg 2, .pos 1, .pos 2]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

/-- Self-calling Horner witness `>+++#+#-#-<@>--#+#<>#++--#+++` (length 29) certifying `K(61462) ≤ 29`. -/
theorem k_61462_le_29 : KLe 61462 29 := by
  let src := ">+++#+#-#-<@>--#+#<>#++--#+++"
  let initB : Body :=
    [.add 1, .add 1, .add 1, .staticCall 1, .add 1, .staticCall 1, .add (-1), .staticCall 1, .add (-1)]
  let suf : Body :=
    [.add (-1), .add (-1), .staticCall 1, .add 1, .staticCall 1, .move (-1), .move 1, .staticCall 1, .add 1]
  let body0 : Body := [.move 1] ++ initB ++ [.move (-1), .dynCall 1, .move 1] ++ suf
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 3 (.add 1)
  let procs : Procs := Procs.ofNonneg [body0, body1]
  have hdec : decode src = ⟨procs⟩ := by decide
  have hp0 : getProc? procs 0 = some body0 := rfl
  have hp1 : getProc? procs 1 = some body1 := rfl
  have hinit : ∀ (t : Tape) (h : Int) (rest : Body), t h = 0 →
      Steps procs ⟨t, h, initB ++ rest, []⟩ ⟨t.set h 86, h, rest, []⟩ := by
    intro t h rest hz
    dsimp only [initB, List.cons_append, List.nil_append]
    apply Steps.trans (Steps.add_ones procs 3 t h _ (inps := []))
    apply Steps.trans (Steps.mul_proc_spec hp1 3 (t.add h 3) h (by simp [hz]) _ (inps := []))
    apply Steps.trans (Steps.add_step _ h 1 _)
    apply Steps.trans (Steps.mul_proc_spec hp1 10 _ h (by simp) _ (inps := []))
    apply Steps.trans (Steps.add_step _ h (-1) _)
    apply Steps.trans (Steps.mul_proc_spec hp1 29 _ h (by simp) _ (inps := []))
    apply Steps.trans (Steps.add_step _ h (-1) _)
    have heq : ((((((t.add h 3).set h ((3 * 3 : Nat) : Int)).add h 1).set h ((3 * 10 : Nat) : Int)).add h (-1)).set h ((3 * 29 : Nat) : Int)).add h (-1) = t.set h 86 := by
      simp [Tape.add_eq_set, Tape.set_set_self]
    rw [heq]
    exact Steps.refl _ _
  have hsuf : ∀ (x : Nat) (t : Tape) (rest : Body), 2 ≤ x → t 2 = (x : Int) →
      Steps procs ⟨t, 2, suf ++ rest, []⟩
        ⟨t.set 2 (((3 * (3 * (3 * (x - 2) + 1)) + 1 : Nat) : Int)), 2, rest, []⟩ := by
    intro x t rest hx2 hx
    dsimp only [suf, List.cons_append, List.nil_append]
    apply Steps.trans (Steps.sub_ones procs 2 t 2 _ (inps := []))
    have h1 : (t.add 2 (-2)) 2 = ((x - 2 : Nat) : Int) := by simp [hx]; omega
    apply Steps.trans (Steps.mul_proc_spec hp1 (x - 2) _ 2 h1 _ (inps := []))
    apply Steps.trans (Steps.add_step _ 2 1 _)
    apply Steps.trans (Steps.mul_proc_spec hp1 (3 * (x - 2) + 1) _ 2 (by simp) _ (inps := []))
    apply Steps.trans (Steps.move_step _ 2 (-1) _)
    apply Steps.trans (Steps.move_step _ (2 + (-1)) 1 _)
    rw [show (2 : Int) + (-1) + 1 = 2 by omega]
    apply Steps.trans (Steps.mul_proc_spec hp1 (3 * (3 * (x - 2) + 1)) _ 2 (by simp) _ (inps := []))
    apply Steps.trans (Steps.add_step _ 2 1 _)
    have heq : ((((((t.add 2 (-2)).set 2 ((3 * (x - 2) : Nat) : Int)).add 2 1).set 2
        ((3 * (3 * (x - 2) + 1) : Nat) : Int)).set 2
        ((3 * (3 * (3 * (x - 2) + 1)) : Nat) : Int)).add 2 1) =
        t.set 2 (((3 * (3 * (3 * (x - 2) + 1)) + 1 : Nat) : Int)) := by
      simp [Tape.add_eq_set, Tape.set_set_self]
    rw [heq]
    exact Steps.refl _ _
  refine ⟨src, by decide, haltsWith_of_decode hdec ?_⟩
  let t1 := Tape.zero.set 1 86
  let outerRest : Body := .schedMove (-1) :: .move 1 :: suf
  let t2 := t1.set 2 86
  let t3 := t2.set 2 2278
  let t4 := t3.set 2 61462
  refine ⟨⟨t4, 2, [], []⟩, ?_, rfl, by simp [t4]⟩
  change Steps procs ⟨Tape.zero, 0, body0, []⟩ _
  dsimp only [body0]
  simp only [List.cons_append, List.append_assoc]
  apply Steps.trans (Steps.move_step Tape.zero 0 1 _)
  apply Steps.trans (hinit Tape.zero 1 _ rfl)
  apply Steps.trans (Steps.move_step t1 1 (-1) _)
  rw [show (1 : Int) + (-1) = 0 by omega]
  apply Steps.trans (Steps.dynCall_enter t1 0 1 0 body0 (.move 1 :: suf)
    (by simp [t1, Tape.zero]) (by simp [t1]) hp0)
  dsimp only [body0]
  simp only [List.cons_append, List.append_assoc]
  apply Steps.trans (Steps.move_step t1 1 1 _)
  apply Steps.trans (hinit t1 2 _ (by simp [t1, Tape.zero]))
  apply Steps.trans (Steps.move_step t2 2 (-1) _)
  rw [show (2 : Int) + (-1) = 1 by omega]
  apply Steps.trans (Steps.dynCall_skip_absent t2 1 1 86 _ (by simp [t2, t1]) rfl)
  apply Steps.trans (Steps.schedMove_step t2 2 (-1) _)
  rw [show (2 : Int) + (-1) = 1 by omega]
  apply Steps.trans (Steps.move_step t2 1 1 _)
  have s1 := hsuf 86 t2 outerRest (by omega) (by simp [t2])
  rw [show (3 * (3 * (3 * (86 - 2) + 1)) + 1 : Nat) = 2278 by decide] at s1
  apply Steps.trans s1
  dsimp only [outerRest]
  apply Steps.trans (Steps.schedMove_step t3 2 (-1) _)
  rw [show (2 : Int) + (-1) = 1 by omega]
  apply Steps.trans (Steps.move_step t3 1 1 _)
  have s2 := hsuf 2278 t3 [] (by omega) (by simp [t3])
  rw [List.append_nil, show (3 * (3 * (3 * (2278 - 2) + 1)) + 1 : Nat) = 61462 by decide] at s2
  exact s2

/-- Short-circuit check for `K(n) ≤ 26` across unary, balanced Horner bases `5, 4, 6, 3, 7, 8, 9`,
    and the explicit witness for `8318`. -/
def checkLe26Fast (n : Nat) : Bool :=
  (n ≤ 26) || (balancedLenFast 5 7 n ≤ 26) || (balancedLenFast 4 8 n ≤ 26) ||
  (balancedLenFast 6 6 n ≤ 26) || (balancedLenFast 3 9 n ≤ 26) ||
  (balancedLenFast 7 6 n ≤ 26) || (balancedLenFast 8 6 n ≤ 26) ||
  (balancedLenFast 9 5 n ≤ 26) || (n == 8318)

theorem checkLe26Fast_sound (n : Nat) (h : checkLe26Fast n = true) : KLe (n : Int) 26 := by
  unfold checkLe26Fast at h
  by_cases h0 : n = 0
  · subst h0
    exact kiLe_mono (by omega) exact_0.toKiLe
  · have hn : 1 ≤ n := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (((((((h1 | h5) | h4) | h6) | h3) | h7) | h8) | h9) | he8318
    · exact kiLe_mono h1 (unary_kiLe n)
    · exact kiLe_mono h5 (balancedLenFast_kiLe 5 7 n (by omega) hn)
    · exact kiLe_mono h4 (balancedLenFast_kiLe 4 8 n (by omega) hn)
    · exact kiLe_mono h6 (balancedLenFast_kiLe 6 6 n (by omega) hn)
    · exact kiLe_mono h3 (balancedLenFast_kiLe 3 9 n (by omega) hn)
    · exact kiLe_mono h7 (balancedLenFast_kiLe 7 6 n (by omega) hn)
    · exact kiLe_mono h8 (balancedLenFast_kiLe 8 6 n (by omega) hn)
    · exact kiLe_mono h9 (balancedLenFast_kiLe 9 5 n (by omega) hn)
    · subst he8318; exact k_8318_le_26

/-- Short-circuit check for `K(n) ≤ 29` across unary, balanced Horner bases `6, 5, 7, 4, 8, 9, 3, 10`,
    and the 7 explicit witnesses above. -/
def checkLe29Fast (n : Nat) : Bool :=
  (n ≤ 29) || (balancedLenFast 6 7 n ≤ 29) || (balancedLenFast 5 7 n ≤ 29) ||
  (balancedLenFast 7 6 n ≤ 29) || (balancedLenFast 4 8 n ≤ 29) ||
  (balancedLenFast 8 6 n ≤ 29) || (balancedLenFast 9 6 n ≤ 29) ||
  (balancedLenFast 3 10 n ≤ 29) || (balancedLenFast 10 5 n ≤ 29) ||
  (n == 51313) || (n == 55178) || (n == 55199) || (n == 57118) ||
  (n == 57759) || (n == 61462) || (n == 64678)

theorem checkLe29Fast_sound (n : Nat) (h : checkLe29Fast n = true) : KLe (n : Int) 29 := by
  unfold checkLe29Fast at h
  by_cases h0 : n = 0
  · subst h0
    exact kiLe_mono (by omega) exact_0.toKiLe
  · have hn : 1 ≤ n := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (((((((((((((((h1 | h6) | h5) | h7) | h4) | h8) | h9) | h3) | h10) |
        he1) | he2) | he3) | he4) | he5) | he6) | he7)
    · exact kiLe_mono h1 (unary_kiLe n)
    · exact kiLe_mono h6 (balancedLenFast_kiLe 6 7 n (by omega) hn)
    · exact kiLe_mono h5 (balancedLenFast_kiLe 5 7 n (by omega) hn)
    · exact kiLe_mono h7 (balancedLenFast_kiLe 7 6 n (by omega) hn)
    · exact kiLe_mono h4 (balancedLenFast_kiLe 4 8 n (by omega) hn)
    · exact kiLe_mono h8 (balancedLenFast_kiLe 8 6 n (by omega) hn)
    · exact kiLe_mono h9 (balancedLenFast_kiLe 9 6 n (by omega) hn)
    · exact kiLe_mono h3 (balancedLenFast_kiLe 3 10 n (by omega) hn)
    · exact kiLe_mono h10 (balancedLenFast_kiLe 10 5 n (by omega) hn)
    · subst he1; exact k_51313_le_29
    · subst he2; exact k_55178_le_29
    · subst he3; exact k_55199_le_29
    · subst he4; exact k_57118_le_29
    · subst he5; exact k_57759_le_29
    · subst he6; exact k_61462_le_29
    · subst he7; exact k_64678_le_29

/-- Binary-tree range check of a boolean predicate `p` on `[lo, lo + 2^depth)`. -/
private def checkTree (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo =>
    checkTree p d lo && checkTree p d (lo + 2 ^ d)

private theorem checkTree_sound (p : Nat → Bool) :
    ∀ (d lo : Nat), checkTree p d lo = true →
      ∀ z, lo ≤ z → z < lo + 2 ^ d → p z = true := by
  intro d
  induction d with
  | zero =>
    intro lo h z hlo hhi
    have heq : z = lo := by omega
    subst heq
    simpa [checkTree] using h
  | succ k ih =>
    intro lo h z hlo hhi
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    by_cases hmid : z < lo + 2 ^ k
    · exact ih lo h.1 z hlo hmid
    · exact ih (lo + 2 ^ k) h.2 z (by omega) (by omega)

-- Check [0, 10240) at bound 26 in ten 1024-element blocks.
private theorem block26_0 : checkTree checkLe26Fast 10 0 = true := by decide
private theorem block26_1 : checkTree checkLe26Fast 10 1024 = true := by decide
private theorem block26_2 : checkTree checkLe26Fast 10 2048 = true := by decide
private theorem block26_3 : checkTree checkLe26Fast 10 3072 = true := by decide
private theorem block26_4 : checkTree checkLe26Fast 10 4096 = true := by decide
private theorem block26_5 : checkTree checkLe26Fast 10 5120 = true := by decide
private theorem block26_6 : checkTree checkLe26Fast 10 6144 = true := by decide
private theorem block26_7 : checkTree checkLe26Fast 10 7168 = true := by decide
private theorem block26_8 : checkTree checkLe26Fast 10 8192 = true := by decide
private theorem block26_9 : checkTree checkLe26Fast 10 9216 = true := by decide

/-- Uniform certified Kolmogorov complexity upper bound on `0..10000`:
    every integer `0 ≤ z ≤ 10000` is produced by a Promo v2 program of length ≤ 26. -/
theorem k_le_26_for_all_upto_10000 :
    ∀ z : Nat, z ≤ 10000 → KLe (z : Int) 26 := by
  intro z hz
  apply checkLe26Fast_sound z
  by_cases c0 : z < 1024
  · exact checkTree_sound checkLe26Fast 10 0 block26_0 z (by omega) c0
  · by_cases c1 : z < 2048
    · exact checkTree_sound checkLe26Fast 10 1024 block26_1 z (by omega) c1
    · by_cases c2 : z < 3072
      · exact checkTree_sound checkLe26Fast 10 2048 block26_2 z (by omega) c2
      · by_cases c3 : z < 4096
        · exact checkTree_sound checkLe26Fast 10 3072 block26_3 z (by omega) c3
        · by_cases c4 : z < 5120
          · exact checkTree_sound checkLe26Fast 10 4096 block26_4 z (by omega) c4
          · by_cases c5 : z < 6144
            · exact checkTree_sound checkLe26Fast 10 5120 block26_5 z (by omega) c5
            · by_cases c6 : z < 7168
              · exact checkTree_sound checkLe26Fast 10 6144 block26_6 z (by omega) c6
              · by_cases c7 : z < 8192
                · exact checkTree_sound checkLe26Fast 10 7168 block26_7 z (by omega) c7
                · by_cases c8 : z < 9216
                  · exact checkTree_sound checkLe26Fast 10 8192 block26_8 z (by omega) c8
                  · exact checkTree_sound checkLe26Fast 10 9216 block26_9 z (by omega) (by omega)

theorem ki_le_26_for_all_upto_10000 :
    ∀ z : Nat, z ≤ 10000 → KiLe (z : Int) 26 :=
  k_le_26_for_all_upto_10000

-- Check [0, 65536) at bound 29 in sixteen 4096-element blocks (composed from 2048-element blocks).
private theorem block29_0  : checkTree checkLe29Fast 12 0     = true := by decide
private theorem block29_1  : checkTree checkLe29Fast 12 4096  = true := by decide
private theorem block29_2  : checkTree checkLe29Fast 12 8192  = true := by decide
private theorem block29_3  : checkTree checkLe29Fast 12 12288 = true := by decide
private theorem block29_4  : checkTree checkLe29Fast 12 16384 = true := by decide
private theorem block29_5  : checkTree checkLe29Fast 12 20480 = true := by decide
private theorem block29_6  : checkTree checkLe29Fast 12 24576 = true := by decide
private theorem block29_7  : checkTree checkLe29Fast 12 28672 = true := by decide
private theorem block29_8  : checkTree checkLe29Fast 12 32768 = true := by decide
private theorem block29_9  : checkTree checkLe29Fast 12 36864 = true := by decide
private theorem block29_10 : checkTree checkLe29Fast 12 40960 = true := by decide
private theorem block29_11 : checkTree checkLe29Fast 12 45056 = true := by decide
private theorem block29_12 : checkTree checkLe29Fast 12 49152 = true := by decide
private theorem block29_13 : checkTree checkLe29Fast 12 53248 = true := by decide
private theorem block29_14 : checkTree checkLe29Fast 12 57344 = true := by decide
private theorem block29_15 : checkTree checkLe29Fast 12 61440 = true := by decide

private theorem checkTree_join {p : Nat → Bool} {d lo : Nat}
    (h1 : checkTree p d lo = true) (h2 : checkTree p d (lo + 2 ^ d) = true) :
    checkTree p (d + 1) lo = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem block29_all : checkTree checkLe29Fast 16 0 = true :=
  checkTree_join
    (checkTree_join
      (checkTree_join (checkTree_join block29_0 block29_1) (checkTree_join block29_2 block29_3))
      (checkTree_join (checkTree_join block29_4 block29_5) (checkTree_join block29_6 block29_7)))
    (checkTree_join
      (checkTree_join (checkTree_join block29_8 block29_9) (checkTree_join block29_10 block29_11))
      (checkTree_join (checkTree_join block29_12 block29_13) (checkTree_join block29_14 block29_15)))

/-- Uniform certified Kolmogorov complexity upper bound across the entire `0..65535` range
    of `bounds/kolmogorov.tsv`: every 16-bit unsigned integer `0 ≤ z ≤ 65535` is produced
    by a Promo v2 program of length ≤ 29. -/
theorem k_le_29_for_all_upto_65535 :
    ∀ z : Nat, z ≤ 65535 → KLe (z : Int) 29 := by
  intro z hz
  exact checkLe29Fast_sound z
    (checkTree_sound checkLe29Fast 16 0 block29_all z (Nat.zero_le z) (by omega))

end Promo.Kolmogorov
