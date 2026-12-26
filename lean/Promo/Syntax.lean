namespace Promo

/-- The six retained symbols of Promo v2 (`+`, `-`, `<`, `>`, `#`, `@`). -/
inductive Symbol where
  | plus
  | minus
  | left
  | right
  | hash
  | atSign
  deriving DecidableEq, Repr, BEq

namespace Symbol

def ofChar? : Char → Option Symbol
  | '+' => some .plus
  | '-' => some .minus
  | '<' => some .left
  | '>' => some .right
  | '#' => some .hash
  | '@' => some .atSign
  | _   => none

def toChar : Symbol → Char
  | .plus   => '+'
  | .minus  => '-'
  | .left   => '<'
  | .right  => '>'
  | .hash   => '#'
  | .atSign => '@'

@[simp] theorem ofChar?_toChar (s : Symbol) : ofChar? (toChar s) = some s := by
  cases s <;> rfl

end Symbol

/-- Discard every character outside the six-symbol alphabet. -/
def filterSymbols (src : String) : List Symbol :=
  src.toList.filterMap Symbol.ofChar?

/-- Render a symbol list back to a canonical six-symbol source string. -/
def renderSymbols (syms : List Symbol) : String :=
  String.ofList (syms.map Symbol.toChar)

theorem filterSymbols_renderSymbols (syms : List Symbol) :
    filterSymbols (renderSymbols syms) = syms := by
  unfold filterSymbols renderSymbols
  simp only [String.toList_ofList]
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    simp [ih]

/-- Decoded Promo v2 instructions, including `><` (`input`) and runtime scheduled return moves. -/
inductive Instr where
  | add (delta : Int)
  | move (delta : Int)
  | input
  | staticCall (target : Nat)
  | dynCall (offset : Nat)
  | schedMove (delta : Int)
  deriving DecidableEq, Repr, BEq

abbrev Body := List Instr

/-- Integer-indexed procedure table for Promo v2.
    `nonneg[n]` is procedure `n` (`n ≥ 0`), and `neg[n]` is procedure `-(n + 1)` (`-1, -2, …`). -/
structure Procs where
  nonneg : List Body
  neg : List Body := []
  deriving DecidableEq, Repr

/-- Construct a procedure table with only nonnegative procedures (`0, 1, 2, …`). -/
def Procs.ofNonneg (nonneg : List Body) : Procs :=
  { nonneg := nonneg, neg := [] }

/-- A decoded Promo v2 program (every finite word over `+-<>#@` has a single unified mode). -/
structure Program where
  procs : Procs
  deriving DecidableEq, Repr

/-- Split a symbol list greedily left to right at every `+-` (positive slot) and
    `-+` (negative slot) separator.
    Returns `(proc0Symbols, taggedRest)` where `true` marks `+-` and `false` marks `-+`. -/
def splitParts : List Symbol → List Symbol × List (Bool × List Symbol)
  | [] => ([], [])
  | .plus :: .minus :: rest =>
    let (hd, tl) := splitParts rest
    ([], (true, hd) :: tl)
  | .minus :: .plus :: rest =>
    let (hd, tl) := splitParts rest
    ([], (false, hd) :: tl)
  | s :: rest =>
    let (hd, tl) := splitParts rest
    (s :: hd, tl)

/-- Partition split chunks into nonnegative (`0, 1, 2, …`) and negative (`-1, -2, …`) raw bodies.
    `+-` takes the rightmost slot whose left neighbor is used (`max + 1`),
    and `-+` takes the leftmost slot whose right neighbor is used (`min - 1`). -/
def splitBodies (syms : List Symbol) : List (List Symbol) × List (List Symbol) :=
  let (hd, tl) := splitParts syms
  (hd :: tl.filterMap (fun (isPos, b) => if isPos then some b else none),
   tl.filterMap (fun (isPos, b) => if !isPos then some b else none))

/-- Scanner state for single-pass structural parsing of a procedure body. -/
inductive ParseMode where
  | normal
  | inHash (acc : Nat)
  | inAt (acc : Nat)

/-- Structurally recursive scanner for a single procedure body.
    Recognizes `><` greedily as `.input`; all other single `+`, `-`, `<`, `>` are
    arithmetic/movement instructions; `#`/`@` runs decode static and dynamic calls. -/
def parseBodyGo : ParseMode → List Symbol → Body
  | .normal, [] => []
  | .inHash acc, [] => [.staticCall acc]
  | .inAt acc, [] => [.dynCall acc]
  | .normal, .right :: .left :: rest => .input :: parseBodyGo .normal rest
  | .normal, .plus :: rest => .add 1 :: parseBodyGo .normal rest
  | .normal, .minus :: rest => .add (-1) :: parseBodyGo .normal rest
  | .normal, .right :: rest => .move 1 :: parseBodyGo .normal rest
  | .normal, .left :: rest => .move (-1) :: parseBodyGo .normal rest
  | .normal, .hash :: rest => parseBodyGo (.inHash 1) rest
  | .normal, .atSign :: rest => parseBodyGo (.inAt 1) rest
  | .inHash acc, .hash :: rest => parseBodyGo (.inHash (2 * acc + 1)) rest
  | .inHash acc, .atSign :: rest => parseBodyGo (.inHash (2 * acc)) rest
  | .inHash acc, .right :: .left :: rest => .staticCall acc :: .input :: parseBodyGo .normal rest
  | .inHash acc, .plus :: rest => .staticCall acc :: .add 1 :: parseBodyGo .normal rest
  | .inHash acc, .minus :: rest => .staticCall acc :: .add (-1) :: parseBodyGo .normal rest
  | .inHash acc, .right :: rest => .staticCall acc :: .move 1 :: parseBodyGo .normal rest
  | .inHash acc, .left :: rest => .staticCall acc :: .move (-1) :: parseBodyGo .normal rest
  | .inAt acc, .atSign :: rest => parseBodyGo (.inAt (acc + 1)) rest
  | .inAt acc, .right :: .left :: rest => .dynCall acc :: .input :: parseBodyGo .normal rest
  | .inAt acc, .plus :: rest => .dynCall acc :: .add 1 :: parseBodyGo .normal rest
  | .inAt acc, .minus :: rest => .dynCall acc :: .add (-1) :: parseBodyGo .normal rest
  | .inAt acc, .right :: rest => .dynCall acc :: .move 1 :: parseBodyGo .normal rest
  | .inAt acc, .left :: rest => .dynCall acc :: .move (-1) :: parseBodyGo .normal rest
  | .inAt acc, .hash :: rest => .dynCall acc :: parseBodyGo (.inHash 1) rest

/-- Scan a single procedure body from left to right into instructions. -/
def parseBody (syms : List Symbol) : Body :=
  parseBodyGo .normal syms

@[simp] theorem parseBody_nil : parseBody [] = [] := rfl
@[simp] theorem parseBody_plus (rest : List Symbol) :
    parseBody (.plus :: rest) = .add 1 :: parseBody rest := rfl
@[simp] theorem parseBody_minus (rest : List Symbol) :
    parseBody (.minus :: rest) = .add (-1) :: parseBody rest := rfl
@[simp] theorem parseBody_input (rest : List Symbol) :
    parseBody (.right :: .left :: rest) = .input :: parseBody rest := rfl
@[simp] theorem parseBody_left (rest : List Symbol) :
    parseBody (.left :: rest) = .move (-1) :: parseBody rest := rfl

theorem parseBody_right_of_ne_left (rest : List Symbol) (h : ∀ r, rest ≠ .left :: r) :
    parseBody (.right :: rest) = .move 1 :: parseBody rest := by
  cases rest with
  | nil => rfl
  | cons s r =>
    cases s with
    | left => exact absurd rfl (h r)
    | plus | minus | right | hash | atSign => rfl

/-- Decode a retained symbol list into a Promo v2 program. -/
def decodeSymbols (syms : List Symbol) : Program :=
  let (nonneg, neg) := splitBodies syms
  { procs := { nonneg := nonneg.map parseBody, neg := neg.map parseBody } }

/-- Decode an arbitrary source string into a Promo v2 program. -/
def decode (src : String) : Program :=
  decodeSymbols (filterSymbols src)

/-- Program length: number of retained symbols in the source. -/
def progLen (src : String) : Nat :=
  (filterSymbols src).length

end Promo
