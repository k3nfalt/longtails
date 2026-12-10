import LongTails.Proofs.GapStrongGrowthExponential
import Mathlib.Tactic

open MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.StrongGrowthSplitDrift

open OracleTemplate.GapStrongGrowth

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma independent_scale_distance {x u g : E} (m : Ω → E)
    (hi : Integrable m P) (hi2 : Integrable (fun ξ => ‖m ξ‖ ^ 2) P)
    (hm : (∫ ξ, m ξ ∂P) = g) (hv : (∫ ξ, ‖m ξ‖^2 ∂P) ≤ 4 * ‖g‖^2)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hlo : h/2 ≤ s * ‖g‖)
    (hdepth : 8*h*‖g‖ ≤ ⟪g,x-u⟫)
    (hmore : s * ‖g‖ ≤ 5*h/4) :
    Integrable (fun ξ => ‖x - s • m ξ - u‖^2) P ∧
    (∫ ξ, ‖x - s • m ξ - u‖^2 ∂P) ≤ ‖x-u‖^2-h^2 := by
  have he (ξ : Ω) : ‖x - s • m ξ - u‖^2 =
      ‖x-u‖^2 - (2*s) * ⟪x-u,m ξ⟫ + s^2 * ‖m ξ‖^2 := by
    rw [show x-s • m ξ-u = (x-u)-s • m ξ by module, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [he]
  have hlin := (hi.const_inner (x-u)).const_mul (2*s)
  have hpart : Integrable (fun ξ => ‖x-u‖^2 - (2*s)*⟪x-u,m ξ⟫) P := (integrable_const (μ := P) (‖x-u‖^2)).sub hlin
  refine ⟨hpart.add (hi2.const_mul _), ?_⟩
  rw [integral_add hpart (hi2.const_mul (s^2)), integral_sub (integrable_const _) hlin,
    integral_const_mul, integral_const_mul, integral_inner hi, hm, real_inner_comm g (x-u)]
  simp only [integral_const, probReal_univ, one_smul]
  have h2 := pow_le_pow_left₀ (mul_nonneg hs (norm_nonneg _)) hmore 2
  nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg s),
    mul_le_mul_of_nonneg_left hdepth hs, mul_le_mul_of_nonneg_left hlo hh, h2, sq_nonneg h]

omit [CompleteSpace E] in
lemma shifted_increment (q a : ℝ) (g d z : E) :
    energyIncrement q a g (d - (32*q*a) • g) z =
    -32*q*a^2*‖g‖^2 + a^2*‖z‖^2 + a*⟪g-z,d⟫ := by
  unfold energyIncrement
  rw [inner_sub_right, real_inner_smul_right, inner_sub_left g z g,
    real_inner_self_eq_norm_sq, real_inner_comm z g]
  ring

lemma mirror_drift [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (m : Ω → E) (hM : Measurable m) (hi : Integrable m P)
    (hi2 : Integrable (fun ξ => ‖m ξ‖^2) P) (g d : E)
    (hm : (∫ ξ, m ξ ∂P) = g) (hv : (∫ ξ, ‖m ξ‖^2 ∂P) ≤ 4*‖g‖^2)
    {R q a : ℝ} (hR : 0 < R) (hq : 1 ≤ q) (ha : 0 < a)
    (hd : ‖d‖ ≤ 2*R) (hsmall : 512*q*a*‖g‖ ≤ R) :
    let h := fun ξ => OracleTemplate.clip (R/(q*a)) (m ξ)
    let U := fun ξ => -32*q*a^2*‖g‖^2 + a^2*‖h ξ‖^2 + a*⟪g-h ξ,d⟫
    Integrable (fun ξ => Real.exp (q/(64*R^2)*U ξ)) P ∧
      (∫ ξ, Real.exp (q/(64*R^2)*U ξ) ∂P) ≤ 1 := by
  have hq' : 0 < q := by linarith
  have hqa := mul_pos hq' ha
  have hM' := div_pos hR hqa
  obtain ⟨hci,hci2,hbias,hcm⟩ := clipped_raw_moments hM hi hi2 hm hM' hv
  have hb : 4*‖g‖^2 / (R/(q*a)) = 4*q*a*‖g‖^2 / R := by field_simp
  rw [hb] at hbias
  have hclip (ξ : Ω) := OracleTemplate.norm_clip_le hM'.le (m ξ)
  have hdist : ‖d - (32*q*a) • g‖ ≤ 4*R := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hqa.le (norm_nonneg g)]
  have hu := clipped_exponential_step
    ((OracleTemplate.measurable_clip _).comp hM) hci hci2 ha.le hR hq hdist hbias hcm
    (show 512*q*a*‖g‖ ≤ 3*R by linarith) (fun ξ => by
      have := (le_div_iff₀ hqa).mp (hclip ξ)
      simpa only [Function.comp_apply, mul_comm (q*a)] using this)
  simpa only [shifted_increment, Function.comp_apply] using hu

end LongTails.Proofs.StrongGrowthSplitDrift
