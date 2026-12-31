import LongTails.Proofs.PowerMarginPanelMarginal
import LongTails.Proofs.PowerMarginPanelMean

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginErosion
open scoped BigOperators

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma strip_mean {g : Grid k d × Grid k d → ℝ} (hg : Light g)
    (A Z : Grid k d)
    {b : ℝ}
    (h : ∀ B, tax B ≤ (𝔼 z, g (clue A Z C.σ C.s, Mask.view A B C.σ z)) +
      (C.waste A + C.waste B + C.waste Z) + b) :
    k*(d:ℝ)/64 ≤ (∫ B, g (clue A Z C.σ C.s, (normer C.σ)⁻¹ • A + (C.σ/normer C.σ) • B)
      ∂stdGaussian (Grid k d)) + (C.waste A + 6*(k*d:ℝ)/C.L + C.waste Z) + b := by
  let p (B : Grid k d) := (clue A Z C.σ C.s, (normer C.σ)⁻¹ • A + (C.σ/normer C.σ) • B)
  let f (z : Mask k d) (B : Grid k d) := g (p (twist z B))
  have hp : Measurable p := by unfold p; fun_prop
  have hf (z : Mask k d) : Light (f z) :=
    (hg.comp hp).comp (g:=iso z) (by fun_prop)
  let μ := stdGaussian (Grid k d)
  have hi : Integrable (fun B => 𝔼 z, f z B) μ := (average_light hf).integrable
  have hw : Integrable C.waste μ := C.waste_light.integrable
  have hu := (tax_mean (k:=k) (d:=d)).trans (integral_mono tax_light.integrable
    ((hi.add (((integrable_const (C.waste A)).add hw).add (integrable_const (C.waste Z)))).add
      (integrable_const b)) h)
  have he (z : Mask k d) : (∫ B, f z B ∂μ) = ∫ B, g (p B) ∂μ :=
    twist_int z (hg.comp hp).meas
  rw [integral_add' (hi.add (((integrable_const _).add hw).add (integrable_const _)))
        (integrable_const _),
      integral_add' hi (((integrable_const _).add hw).add (integrable_const _)),
      integral_add' ((integrable_const _).add hw) (integrable_const _),
      integral_add' (integrable_const _) hw,average_integral hf] at hu
  simp only [he,Fintype.expect_const,integral_const,probReal_univ,one_smul] at hu
  exact hu.trans (add_le_add (add_le_add le_rfl
    (add_le_add (add_le_add le_rfl C.waste_mean) le_rfl)) le_rfl)

end Scale

end LongTails.Proofs.PowerMarginPanel
