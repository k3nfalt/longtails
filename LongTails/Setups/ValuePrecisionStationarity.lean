import LongTails.Setups.HighDimensionalCorruptedFirstOrderNonconvex

open OracleTemplate

namespace LongTails.Setups.ValuePrecisionStationarity

open CorruptedFirstOrderNonconvex hiding Params spec accurate

structure Params extends toBase : CorruptedFirstOrderNonconvex.Params where
  η : ℝ

def accurate (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)
    (x : Space p.d) (r : ℝ × Space p.d) : Prop :=
  |r.1 - f x| ≤ p.η ∧ r.2 = g x

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Space p.d → ℝ
  Query p := Space p.d
  Reply p := ℝ × Space p.d
  Output p := Space p.d
  publicInput p := p
  valid p := 0 ≤ p.η ∧ HighDimensionalCorruptedFirstOrderNonconvex.spec.valid p.toBase
  admissible p f O :=
    (∀ x, HasGradientAt f (gradient f x) x) ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) ∧
    (∃ lower : ℝ, (∀ x, lower ≤ f x) ∧ f p.x0 - lower ≤ p.Δ) ∧
    ∃ g : Space p.d → Space p.d, (∀ x, ‖g x - gradient f x‖ ≤ p.ε / 8) ∧
      ∀ h, Reachable O h → errors (accurate p f g) h ≤ p.k
  successful p := CorruptedFirstOrderNonconvex.spec.successful p.toBase

end LongTails.Setups.ValuePrecisionStationarity
