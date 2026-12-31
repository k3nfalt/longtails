import LongTails.Proofs.PowerMarginErosionScale
import Mathlib.Probability.Distributions.Gaussian.Fernique

open Real MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginErosion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def normer (s : ℝ) := √(1+s^2)

lemma normer_pos (s : ℝ) : 0 < normer s := by unfold normer; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma turn (s : ℝ) (p : E × E) :
    let z := ContinuousLinearMap.rotation (arctan s) p
    z.1 - s • z.2 = normer s • p.1 ∧
    z.1 = (normer s)⁻¹ • p.1 + (s/normer s) • p.2 := by
  simp only [ContinuousLinearMap.rotation_apply,cos_arctan,sin_arctan,one_div]
  constructor
  · have ha : (√(1+s^2))⁻¹ + s*(s/√(1+s^2)) = normer s := by
      unfold normer
      field_simp
      nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 1+s^2)]
    rw [←ha]
    module
  rfl

lemma turn_mean (s : ℝ) {f : E × E → ℝ} (hf : Light f) :
    (∫ G, ∫ W, f (G - s • W,G) ∂stdGaussian E ∂stdGaussian E) =
    ∫ B, ∫ Z, f (normer s • B, (normer s)⁻¹ • B + (s/normer s) • Z)
      ∂stdGaussian E ∂stdGaussian E := by
  let u (p : E × E) := (p.1-s • p.2,p.1)
  let v (p : E × E) := (normer s • p.1, (normer s)⁻¹ • p.1 + (s/normer s) • p.2)
  let μ := stdGaussian E
  have hu := hf.comp (by unfold u; fun_prop : Measurable u)
  have hv := hf.comp (by unfold v; fun_prop : Measurable v)
  rw [←integral_prod _ (hu.integrable (μ:=μ.prod μ)),←integral_prod _ (hv.integrable (μ:=μ.prod μ))]
  have he := integral_map (μ:=μ.prod μ)
    (show AEMeasurable (ContinuousLinearMap.rotation (arctan s)) _ from by fun_prop)
    hu.meas.aestronglyMeasurable
  rw [IsGaussian.map_rotation_eq_self (μ:=μ) (integral_id_stdGaussian (E:=E))] at he
  refine he.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro p
  dsimp only [u,v]
  rw [(turn s p).1,(turn s p).2]

end LongTails.Proofs.PowerMarginPanel
