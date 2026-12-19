import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.EquivFin

namespace LongTails.Algorithms.FeedbackPackets

noncomputable section

abbrev Code (d : ℕ) := Fin d → ℤ

def size {d : ℕ} (z : Code d) : ℕ := ∑ j, (z j).natAbs

def unary : {d : ℕ} → Code d → List Bool
  | 0, _ => []
  | _ + 1, z => decide (z 0 < 0) ::
      (List.replicate (z 0).natAbs true ++ false :: unary (Fin.tail z))

def width (d B : ℕ) := 2 * d + 2 * B

abbrev Ink (d B : ℕ) := Fin (width d B + 1) → Bool

variable {d : ℕ}

def admissible (B : ℕ) (paint : Code d → Ink d B) : Prop :=
  ∀ x y, size (x - y) ≤ 2 * B → paint x = paint y → x = y

open Classical in
def color (d B : ℕ) : Code d → Ink d B :=
  if h : ∃ paint : Code d → Ink d B, admissible B paint then h.choose
  else fun _ _ => false

def pack (B k : ℕ) (z : Code d) : List Bool :=
  if k = 0 then List.ofFn (color d B z) else unary z

def wire (B k : ℕ) (z : Code d) : List Bool :=
  pack B k z ++ List.replicate 64 false

open Classical in
def unpack (B k : ℕ) (own : Code d) (bits : List Bool) : Code d :=
  if h : ∃ z, wire B k z = bits ∧ (k = 0 → size (z + own) ≤ B) then h.choose else 0

end

end LongTails.Algorithms.FeedbackPackets
