import LongTails.Proofs.PowerMarginTame

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

namespace Grid

variable (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ) (M : Model)

open PowerMarginFibre

scoped instance : BorelSpace B.E := vector_borel (Index d B.J B.I)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma target_sq {B : Grid d} (hd : 0 < d) :
    (∫ x, ‖B.direction x‖^2 ∂stdGaussian B.E) = 1 := by
  have hm : Measurable B.principal :=
    (LinearMap.adjoint (main d B.J B.I).toLinearMap).continuous_of_finiteDimensional.measurable
  have hh : (stdGaussian B.E).map B.principal = stdGaussian (Space d) :=
    gaussian (main d B.J B.I)
  have he := GatedEscapeGaussian.integral_norm_sq_stdGaussian (E:=Space d)
  rw [←hh,integral_map hm.aemeasurable (by fun_prop),finrank_euclideanSpace_fin] at he
  simp only [direction,norm_smul,mul_pow,Real.norm_of_nonneg (show 0 ≤ (√d)⁻¹ by positivity),
    inv_pow,sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)]
  rw [integral_const_mul,he,inv_mul_cancel₀ (by positivity)]

lemma nice : MemLp B.direction 2 (stdGaussian B.E) := by
  have hh : MemLp B.principal 2 (stdGaussian B.E) :=
    (LinearMap.adjoint (main d B.J B.I).toLinearMap).toContinuousLinearMap.comp_memLp'
      (IsGaussian.memLp_two_id (μ:=stdGaussian B.E))
  exact hh.const_smul ((√d)⁻¹)

variable {B} {k : ℕ}

lemma Stable.extract (H : B.Stable k) {f : B.E → ℝ} (hi : Integrable f (stdGaussian B.E))
    (hb : ∀ x, f x ≤ ‖B.direction x‖)
    (ha : -(1/32:ℝ) ≤ ∫ x, f x ∂stdGaussian B.E) :
    ∃ x, B.Fit x ∧ -(1/16:ℝ) ≤ f x := by
  classical
  let μ := stdGaussian B.E
  let D := {x | ¬B.Fit x}
  let U := toMeasurable μ D
  have hm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hs : μ.real U ≤ 1/2^20 := by
    unfold U Measure.real
    rw [measure_toMeasurable]
    exact H.bad
  by_contra! h
  have hu : Integrable (fun x => ‖B.direction x‖^2) μ :=
    (B.nice).integrable_norm_pow' (p:=2)
  have he := integral_mono hi (((integrable_const (-(1/16:ℝ))).add
    ((integrable_const (257:ℝ)).indicator hm)).add (hu.div_const 1024)) (fun x => by
      simp only [Pi.add_apply]
      rw [Set.indicator_apply]
      split
      next hx => nlinarith only [hb x,sq_nonneg (‖B.direction x‖-512)]
      next hx =>
        have hg : B.Fit x := of_not_not fun hn => hx (subset_toMeasurable μ D hn)
        linarith only [h x hg,sq_nonneg ‖B.direction x‖])
  rw [integral_add' ((integrable_const _).add ((integrable_const _).indicator hm))
    (hu.div_const _)] at he
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hm),integral_const,
    integral_indicator hm,setIntegral_const,integral_div,target_sq H.hd] at he
  simp only [probReal_univ,smul_eq_mul] at he
  linarith only [ha,he,hs]

end Grid

end LongTails.Proofs.PowerMarginBackdrop
