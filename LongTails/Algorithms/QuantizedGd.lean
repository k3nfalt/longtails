import LongTails.Setups.BitBudgetedSmoothNonconvex
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Sqrt

open OracleTemplate

namespace LongTails.Algorithms.QuantizedGd

open LongTails.Setups.BitBudgetedSmoothNonconvex

abbrev Code (d : ℕ) := Fin d → Bool × Fin (5 * d / 2 + 1)

noncomputable def quantize {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : Code d := fun i =>
  (decide (0 ≤ g i),
    ⟨min ⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ (5 * d / 2),
      Nat.lt_succ_of_le (min_le_right _ _)⟩)

noncomputable def direction {d : ℕ} (c : Code d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (if (c i).1 then 1 else -1) * (((c i).2 : ℕ) : ℝ)

def SmallCode {d : ℕ} (c : Code d) : Prop := ∑ i, ((c i).2 : ℕ) ≤ 5 * d / 2

abbrev Word (p : Params) (m : ℕ) := Fin m → Message p

def blank (p : Params) : Message p := ⟨0, Nat.two_pow_pos p.B⟩

noncomputable def packing (p : Params) (m : ℕ) :
    (Code p.d × Bool → Word p m) × (Word p m → Code p.d × Bool) :=
  haveI : Nonempty (Message p) := ⟨blank p⟩
  Classical.epsilon fun ed => ∀ y : Code p.d × Bool, SmallCode y.1 → ed.2 (ed.1 y) = y

noncomputable def blocks (p : Params) : ℕ := ⌈5 * (p.d : ℝ) / p.B⌉₊

noncomputable def stepSize (p : Params) : ℝ := 6 * p.ε / (25 * p.L * Real.sqrt p.d)

noncomputable def quantizedGd (p : Params) :
    Algorithm (Point p × Encoder p) (Message p) (Point p) where
  State := Point p × ℕ × (ℕ → Message p)
  initial _ := (p.x0, 0, fun _ => blank p)
  query s := (0, (s.1, fun vg =>
    if h : s.2.1 < blocks p then
      (packing p (blocks p)).1 (quantize vg.2, decide (‖vg.2‖ ≤ p.ε)) ⟨s.2.1, h⟩
    else blank p))
  update s r :=
    if s.2.1 + 1 = blocks p then
      (if ((packing p (blocks p)).2 fun j => Function.update s.2.2 s.2.1 r j).2 then s.1
        else s.1 - stepSize p •
          direction ((packing p (blocks p)).2 fun j => Function.update s.2.2 s.2.1 r j).1,
        0, Function.update s.2.2 s.2.1 r)
    else (s.1, s.2.1 + 1, Function.update s.2.2 s.2.1 r)
  output s := s.1

end LongTails.Algorithms.QuantizedGd
