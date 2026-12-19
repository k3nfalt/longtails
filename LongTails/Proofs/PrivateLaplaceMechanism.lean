import LongTails.TemplatePrivate
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Filter
open scoped ENNReal

namespace OracleTemplate.PrivateLaplaceMechanism

noncomputable def rad (b t : ℝ) : ℝ := (2 * b)⁻¹ * Real.exp (-(b⁻¹ * |t|))

noncomputable def dens (b t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (rad b t)

noncomputable def laplace (b : ℝ) : Measure ℝ := volume.withDensity (dens b)

lemma measurable_rad (b : ℝ) : Measurable (fun t : ℝ => rad b t) := by
  simp only [rad]
  fun_prop

lemma measurable_dens (b : ℝ) : Measurable (fun t : ℝ => dens b t) :=
  ENNReal.measurable_ofReal.comp (measurable_rad b)

lemma rad_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ rad b t :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.exp_pos _).le

lemma rad_pos {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 < rad b t :=
  mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)

lemma integral_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, Real.exp (-(b⁻¹ * |t|)) = 2 * b := by
  rw [integral_comp_abs (f := fun t : ℝ => Real.exp (-(b⁻¹ * t)))]
  have hI : ∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-(b⁻¹ * t)) = b := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := b⁻¹) one_pos
      (inv_pos.mpr hb)
    rw [Real.Gamma_one, mul_one, one_div, inv_inv, Real.rpow_one] at hg
    refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)).trans hg
    rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
  rw [hI]

lemma integral_rad {b : ℝ} (hb : 0 < b) : ∫ t : ℝ, rad b t = 1 := by
  have hfun : (fun t : ℝ => rad b t) =
      fun t => (2 * b)⁻¹ * Real.exp (-(b⁻¹ * |t|)) := by
    funext t
    simp only [rad]
  calc ∫ t : ℝ, rad b t
      = (2 * b)⁻¹ * ∫ t : ℝ, Real.exp (-(b⁻¹ * |t|)) := by
        rw [hfun, integral_const_mul]
    _ = 1 := by
        rw [integral_exp_neg_abs hb,
          inv_mul_cancel₀ (ne_of_gt (by positivity : (0 : ℝ) < 2 * b))]

lemma lintegral_dens {b : ℝ} (hb : 0 < b) : ∫⁻ t : ℝ, dens b t = 1 := by
  have hEq : (∫⁻ t : ℝ, dens b t) = ∫⁻ t : ℝ, ENNReal.ofReal (rad b t) := rfl
  rw [hEq, ← ENNReal.toReal_eq_one_iff,
    ← integral_eq_lintegral_of_nonneg_ae (μ := volume) (f := fun t : ℝ => rad b t)
      (Eventually.of_forall (rad_nonneg hb)) (measurable_rad b).aestronglyMeasurable]
  exact integral_rad hb

lemma isProbabilityMeasure_laplace {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (laplace b) where
  measure_univ := by
    rw [laplace, withDensity_apply _ MeasurableSet.univ]
    simpa using lintegral_dens hb

lemma integrableOn_sq_exp_neg_abs_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(b⁻¹ * |t|))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := b⁻¹)
    (by norm_num) one_pos (inv_pos.mpr hb)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  show t ^ 2 * Real.exp (-b⁻¹ * t ^ 1) = t ^ 2 * Real.exp (-(b⁻¹ * |t|))
  rw [Real.rpow_one, abs_of_pos (show (0 : ℝ) < t from ht)]
  rw [show -b⁻¹ * t = -(b⁻¹ * t) by ring]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma integrableOn_sq_exp_neg_abs_Iic {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(b⁻¹ * |t|))) (Iic 0) := by
  have h := integrableOn_sq_exp_neg_abs_Ioi (b := b) hb
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_sq, abs_neg]
  exact (integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ))).mpr h

lemma integrable_sq_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(b⁻¹ * |t|))) := by
  rw [← integrableOn_univ, ← Ioi_union_Iic (a := (0 : ℝ)), integrableOn_union]
  exact ⟨integrableOn_sq_exp_neg_abs_Ioi hb, integrableOn_sq_exp_neg_abs_Iic hb⟩

lemma integral_sq_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-(b⁻¹ * |t|)) = 4 * b ^ 3 := by
  have h := integral_comp_abs (f := fun t : ℝ => t ^ 2 * Real.exp (-(b⁻¹ * t)))
  simp only [sq_abs] at h
  rw [h]
  have hI : ∫ t : ℝ in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(b⁻¹ * t)) = b ^ 3 * 2 := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := b⁻¹)
      (by norm_num) (inv_pos.mpr hb)
    have hG : Real.Gamma 3 = 2 := by
      simp
    rw [hG, one_div, inv_inv] at hg
    have hb3 : b ^ ((3 : ℝ)) = b ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast b 3
    rw [hb3] at hg
    refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)).trans hg
    rw [show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast]
  rw [hI]
  ring

lemma integral_rad_sq {b : ℝ} (hb : 0 < b) : ∫ t : ℝ, t ^ 2 * rad b t = 2 * b ^ 2 := by
  have hfun : (fun t : ℝ => t ^ 2 * rad b t) =
      fun t => (2 * b)⁻¹ * (t ^ 2 * Real.exp (-(b⁻¹ * |t|))) := by
    funext t
    simp only [rad, mul_comm, mul_left_comm]
  rw [hfun, integral_const_mul, integral_sq_exp_neg_abs hb]
  field_simp
  norm_num

lemma integrable_rad_sq {b : ℝ} (hb : 0 < b) : Integrable (fun t : ℝ => t ^ 2 * rad b t) := by
  have hE : Integrable (fun t : ℝ => (2 * b)⁻¹ * (t ^ 2 * Real.exp (-(b⁻¹ * |t|)))) :=
    (integrable_sq_exp_neg_abs hb).const_mul (2 * b)⁻¹
  refine hE.congr ?_
  filter_upwards with t
  simp only [rad, mul_comm, mul_left_comm]

lemma lintegral_sq_laplace {b : ℝ} (hb : 0 < b) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂laplace b = ENNReal.ofReal (2 * b ^ 2) := by
  have hfun : ∀ t : ℝ, (dens b * fun s => ENNReal.ofReal (s ^ 2)) t =
      ENNReal.ofReal (t ^ 2 * rad b t) := by
    intro t
    rw [Pi.mul_apply, mul_comm, dens, ← ENNReal.ofReal_mul (sq_nonneg t)]
  rw [laplace, lintegral_withDensity_eq_lintegral_mul _ (measurable_dens b) (by fun_prop),
    lintegral_congr hfun,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_rad_sq hb)
      (Eventually.of_forall fun t => mul_nonneg (sq_nonneg t) (rad_nonneg hb t))]
  rw [integral_rad_sq hb]

lemma integrable_sq_laplace {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => t ^ 2) (laplace b) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg t),
    lintegral_sq_laplace hb]
  exact ENNReal.ofReal_lt_top

lemma integral_sq_laplace {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 ∂laplace b = 2 * b ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg t)
    (by fun_prop), lintegral_sq_laplace hb, ENNReal.toReal_ofReal (by positivity)]

lemma laplace_shift_le {b : ℝ} (hb : 0 < b) (d : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    laplace b {t : ℝ | t + d ∈ A} ≤
      ENNReal.ofReal (Real.exp (|d| / b)) * laplace b A := by
  have hexp : 0 ≤ Real.exp (|d| / b) := (Real.exp_pos _).le
  have hS : MeasurableSet {t : ℝ | t + d ∈ A} :=
    hA.preimage (measurable_id.add_const d)
  have hstep : ∀ t : ℝ,
      {t : ℝ | t + d ∈ A}.indicator (dens b) t =
        A.indicator (fun s => dens b (s - d)) (t + d) := by
    intro t
    by_cases h : t + d ∈ A
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | t + d ∈ A} from h),
        Set.indicator_of_mem h]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | t + d ∈ A} from h),
        Set.indicator_of_notMem h]
  have hleft : ∫⁻ t in {t : ℝ | t + d ∈ A}, dens b t =
      ∫⁻ s in A, dens b (s - d) := by
    rw [← lintegral_indicator hS]
    rw [lintegral_congr hstep,
      lintegral_add_right_eq_self (fun t => A.indicator (fun s => dens b (s - d)) t) d]
    exact lintegral_indicator hA (fun s => dens b (s - d))
  have hmono : ∫⁻ s in A, dens b (s - d) ≤
      ∫⁻ s in A, ENNReal.ofReal (Real.exp (|d| / b) * rad b s) := by
    refine setLIntegral_mono ?_ (fun s _ => ?_)
    · exact ENNReal.measurable_ofReal.comp ((measurable_rad b).const_mul _)
    · refine ENNReal.ofReal_le_ofReal ?_
      have h2 : |s| ≤ |s - d| + |d| := by simpa using abs_add_le (s - d) d
      have h3 : b⁻¹ * |s| ≤ b⁻¹ * (|s - d| + |d|) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hb.le)
      have h4 : b⁻¹ * (|s - d| + |d|) = b⁻¹ * |s - d| + b⁻¹ * |d| := by ring
      have h1 : Real.exp (-(b⁻¹ * |s - d|)) ≤ Real.exp (b⁻¹ * |d| - b⁻¹ * |s|) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
      calc rad b (s - d) = (2 * b)⁻¹ * Real.exp (-(b⁻¹ * |s - d|)) := by
            simp only [rad]
        _ ≤ (2 * b)⁻¹ * Real.exp (b⁻¹ * |d| - b⁻¹ * |s|) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity))
        _ = Real.exp (|d| / b) * rad b s := by
            have hd : Real.exp (|d| / b) = Real.exp (b⁻¹ * |d|) := by
              rw [div_eq_mul_inv, mul_comm]
            rw [hd]
            simp only [rad]
            rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
            ring
  calc laplace b {t : ℝ | t + d ∈ A}
      = ∫⁻ t in {t : ℝ | t + d ∈ A}, dens b t := by
        rw [laplace, withDensity_apply _ hS]
    _ = ∫⁻ s in A, dens b (s - d) := hleft
    _ ≤ ∫⁻ s in A, ENNReal.ofReal (Real.exp (|d| / b) * rad b s) := hmono
    _ = ENNReal.ofReal (Real.exp (|d| / b)) * ∫⁻ s in A, dens b s := by
        rw [← lintegral_const_mul'' (ENNReal.ofReal (Real.exp (|d| / b)))
          (measurable_dens b).aemeasurable]
        refine setLIntegral_congr_fun hA (fun s _ => ?_)
        simp only [dens, ENNReal.ofReal_mul hexp]
    _ = ENNReal.ofReal (Real.exp (|d| / b)) * laplace b A := by
        rw [laplace, withDensity_apply _ hA]

lemma dp_shift {b ε δ : ℝ} (hb : 0 < b) {c c' : ℝ}
    (hc : |c - c'| / b ≤ ε) :
    DP ε δ ((laplace b).map (fun z : ℝ => c + z)) ((laplace b).map (fun z : ℝ => c' + z)) := by
  intro S hS
  have hc1 : Measurable (fun z : ℝ => c + z) := measurable_const.add measurable_id
  have hc2 : Measurable (fun z : ℝ => c' + z) := measurable_const.add measurable_id
  rw [Measure.map_apply hc1 hS, Measure.map_apply hc2 hS]
  have hshift := laplace_shift_le hb (d := c - c') (A := {z : ℝ | c' + z ∈ S})
    (hS.preimage hc2)
  have hset : {t : ℝ | t + (c - c') ∈ {z : ℝ | c' + z ∈ S}} = {z : ℝ | c + z ∈ S} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    have harith : c' + (t + (c - c')) = c + t := by ring
    rw [harith]
  rw [hset] at hshift
  have hexp : ENNReal.ofReal (Real.exp (|c - c'| / b)) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hc)
  calc laplace b {z : ℝ | c + z ∈ S}
      ≤ ENNReal.ofReal (Real.exp (|c - c'| / b)) * laplace b {z : ℝ | c' + z ∈ S} := hshift
    _ ≤ ENNReal.ofReal (Real.exp ε) * laplace b {z : ℝ | c' + z ∈ S} := by
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp ε) * laplace b {z : ℝ | c' + z ∈ S} + ENNReal.ofReal δ :=
        le_self_add

end OracleTemplate.PrivateLaplaceMechanism
