import LongTails.Setups.SharpLipschitzConvex
import LongTails.Setups.CorruptedFirstOrderNonconvex

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.CorruptedSharpConvex

abbrev Space := CorruptedFirstOrderNonconvex.Space

structure Params extends SharpLipschitzConvex.Params where
  k : ℕ

def Supports {d : ℕ} (f : Space d → ℝ) (x g : Space d) : Prop :=
  ∀ y, f x + ⟪g, y - x⟫ ≤ f y

noncomputable def faults {d : ℕ} (f : Space d → ℝ) (h : List ((Fin 1 × Space d) × Space d)) : ℕ := by
  classical exact (h.filter fun e => ¬ Supports f e.1.2 e.2).length

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Space p.d → ℝ
  Query p := Space p.d
  Reply p := Space p.d
  Output p := Space p.d
  publicInput p := p
  valid p := SharpLipschitzConvex.spec.valid p.toParams
  admissible p f O :=
    ConvexOn ℝ Set.univ f ∧
    (∀ x y, |f x - f y| ≤ p.L * ‖x - y‖) ∧
    (∃ z, IsMinOn f Set.univ z ∧ ‖p.x0 - z‖ ≤ p.D) ∧
    (∀ x, ∃ z, IsMinOn f Set.univ z ∧ p.μ * ‖x - z‖ ≤ f x - f z) ∧
    ∀ h, CorruptedFirstOrderNonconvex.Reachable O h → faults f h ≤ p.k
  successful p f out P :=
    ∃ z, IsMinOn f Set.univ z ∧ ∃ risk : _ → ℝ, Integrable risk (P : Measure _) ∧
      (∀ᵐ ω ∂(P : Measure _), f (out ω) - f z ≤ risk ω) ∧ (∫ ω, risk ω ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.CorruptedSharpConvex
