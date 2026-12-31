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

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma ignore_waste {g : Grid k d → ℝ} (hg : Light g) {a b c : ℝ}
    (h : ∀ A, a ≤ g A + (C.waste A + b) + c) :
    a ≤ (∫ A, g A ∂stdGaussian (Grid k d)) + (6*(k*d:ℝ)/C.L+b) + c := by
  have hw : Integrable C.waste (stdGaussian (Grid k d)) := C.waste_light.integrable
  have ht := integral_mono (integrable_const a)
    ((hg.integrable.add (hw.add (integrable_const b))).add (integrable_const c)) h
  rw [integral_add' (hg.integrable.add (hw.add (integrable_const _))) (integrable_const _),
      integral_add' hg.integrable (hw.add (integrable_const _)),
      integral_add' hw (integrable_const _)] at ht
  simp only [integral_const,probReal_univ,one_smul] at ht
  exact ht.trans (add_le_add (add_le_add le_rfl (add_le_add C.waste_mean le_rfl)) le_rfl)

variable {g : Grid k d × Grid k d → ℝ}

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma stage_one (hg : Light g) (Z : Grid k d) {b : ℝ}
    (h : ∀ A, k*(d:ℝ)/64 ≤
      (∫ B, g (clue A Z C.σ C.s, (normer C.σ)⁻¹ • A + (C.σ/normer C.σ) • B)
        ∂stdGaussian (Grid k d)) + (C.waste A + 6*(k*d:ℝ)/C.L + C.waste Z) + b) :
    k*(d:ℝ)/64 ≤ (∫ G, ∫ W, g (G-C.σ • W - √(C.s^2-C.σ^2) • Z,G)
      ∂stdGaussian (Grid k d) ∂stdGaussian (Grid k d)) +
      (C.waste Z + 12*(k*d:ℝ)/C.L) + b := by
  let f (p : Grid k d × Grid k d) := g (p.1 - √(C.s^2-C.σ^2) • Z,p.2)
  have hf : Light f := hg.comp (by fun_prop)
  let v (A B : Grid k d) := f (normer C.σ • A,(normer C.σ)⁻¹ • A+(C.σ/normer C.σ) • B)
  have hv : Light (Function.uncurry v) := hf.comp (by fun_prop)
  have hu := C.ignore_waste (marginal hv (stdGaussian (Grid k d))) (b:=6*(k*d:ℝ)/C.L+C.waste Z)
    (c:=b) (a:=k*(d:ℝ)/64) (fun A => by rw [←add_assoc (C.waste A)]; exact h A)
  refine hu.trans ?_
  have he := turn_mean C.σ hf
  unfold v
  rw [←he]
  exact le_of_eq (by ring)

end Scale

end LongTails.Proofs.PowerMarginPanel
