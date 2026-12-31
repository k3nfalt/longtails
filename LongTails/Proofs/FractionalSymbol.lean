import LongTails.Algorithms.FractionalKernel
import Mathlib.Analysis.Complex.MeanValue

noncomputable section

open Complex Metric Real LongTails.Algorithms.Fractional
open scoped ComplexConjugate

namespace LongTails.Proofs.Fractional

def symbol (p : ℝ) (z : ℂ) := (1 - z) ^ (p : ℂ)

variable {p : ℝ}

lemma symbol_regular (hp : 0 < p) : DiffContOnCl ℂ (symbol p) (ball 0 1) := by
  constructor
  · intro z hz
    have h : ‖z‖ < 1 := by simpa using hz
    have hs : 1 - z ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simp only [sub_re, one_re]
      linarith [re_le_norm z]
    exact (((differentiableAt_const (𝕜 := ℂ) (1 : ℂ)).sub
      (differentiableAt_id (x := z))).cpow_const (c := (p : ℂ)) hs).differentiableWithinAt
  · intro z hz
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)] at hz
    have h : ‖z‖ ≤ 1 := by simpa using hz
    have hs : 0 ≤ (1 - z).re := by
      simp only [sub_re, one_re]
      linarith [re_le_norm z]
    exact ((Complex.continuousAt_cpow_const_of_re_pos (.inl hs) (by simpa using hp :
      0 < (p : ℂ).re)).comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt

lemma symbol_coeff (hp : 0 < p) (k : ℕ) :
    circleAverage (fun z : ℂ => z⁻¹ ^ k * symbol p z) 0 1 = ↑(coeff p k) := by
  have hc := (symbol_regular hp).hasFPowerSeriesOnBall (R := 1) (by norm_num)
  have he : HasFPowerSeriesAt (symbol p)
      ((binomialSeries ℂ (p : ℂ)).compContinuousLinearMap (-1)) 0 := by
    have h : HasFPowerSeriesOnBall (fun x : ℂ => (1 + x) ^ (p : ℂ))
        (binomialSeries ℂ (p : ℂ)) (-0) 1 := by
      simpa using (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (p : ℂ)))
    unfold symbol
    simpa [Function.comp_def, sub_eq_add_neg] using!
      (h.compContinuousLinearMap (u := -1) (x := (0 : ℂ))).hasFPowerSeriesAt
  have h := hc.hasFPowerSeriesAt.eq_formalMultilinearSeries he
  have hv := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s k fun _ => 1) h
  simp only [NNReal.coe_one, cauchyPowerSeries_apply, sub_zero, one_div, smul_eq_mul] at hv
  rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
  simp only [sub_zero, smul_eq_mul]
  simp_rw [mul_left_comm _ (_ ^ k) (symbol p _)]
  rw [hv]
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply, binomialSeries_apply]
  have heq : Ring.choose (p : ℂ) k = ↑(Ring.choose p k) :=
    (Ring.map_choose Complex.ofRealHom p k).symm
  simp [heq, coeff, Function.comp_def, List.ofFn_const]

lemma symbol_moment (hp : 0 < p) (i j : ℕ) :
    circleAverage (fun z : ℂ => (conj z ^ i * z ^ j) * symbol p z) 0 1 =
      if j ≤ i then ↑(coeff p (i - j)) else 0 := by
  have hu (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |(1 : ℝ)|) : conj z * z = 1 := by
    have hn : ‖z‖ = 1 := by simpa using hz
    rw [mul_comm, Complex.mul_conj', hn]
    norm_num
  split_ifs with h
  · rw [← symbol_coeff hp]
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' := hu z hz
    have hci : conj z = z⁻¹ := eq_inv_of_mul_eq_one_left hz'
    dsimp only
    rw [show conj z ^ i = conj z ^ (i - j) * conj z ^ j by rw [← pow_add, Nat.sub_add_cancel h],
      mul_assoc (conj z ^ (i - j)), ← mul_pow, hz', one_pow, mul_one, hci]
  · have hd : DiffContOnCl ℂ (fun z : ℂ => z ^ (j - i) * symbol p z) (ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact ⟨(differentiableOn_id.pow _).mul (symbol_regular hp).1,
        (continuousOn_id.pow _).mul (symbol_regular hp).2⟩
    refine (Real.circleAverage_congr_sphere (f₂ := fun z => z ^ (j - i) * symbol p z)
      ?_).trans (hd.circleAverage.trans ?_)
    · intro z hz
      dsimp only
      rw [show z ^ j = z ^ i * z ^ (j - i) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
        ← mul_assoc, ← mul_pow, hu z hz, one_pow, one_mul]
    · simp [zero_pow (show j - i ≠ 0 by omega)]

lemma symbol_sector (hp : 0 < p) (hp' : p < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    Real.cos (p * (π / 2)) * ‖symbol p z‖ ≤ (symbol p z).re := by
  have ht : |arg (1 - z)| ≤ π / 2 := by
    apply abs_arg_le_pi_div_two_iff.mpr
    simp only [sub_re, one_re]
    linarith [re_le_norm z]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (arg (1 - z) * p))
    (show p * (π / 2) ≤ π by nlinarith [Real.pi_pos])
    (by rw [abs_mul, abs_of_pos hp, mul_comm]; gcongr)
  rw [Real.cos_abs] at hc
  unfold symbol
  rw [Complex.norm_cpow_real, Complex.cpow_ofReal, Complex.re_ofReal_mul]
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

def wave {n : ℕ} (x : Fin n → ℂ) (z : ℂ) := ∑ i, z ^ i.val * x i

def form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) :=
  ∑ i, ∑ j, (conj (x i) * x j) * (A i j : ℂ)

lemma form_average (hp : 0 < p) {n : ℕ} (x : Fin n → ℂ) :
    form (triangle p n) x =
      circleAverage (fun z => (conj (wave x z) * wave x z) * symbol p z) 0 1 := by
  have hc : ContinuousOn (symbol p) (sphere 0 1) :=
    (symbol_regular hp).continuousOn.mono (by
      rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact sphere_subset_closedBall)
  let f (i j : Fin n) (z : ℂ) :=
    (conj (x i) * x j) • ((conj z ^ i.val * z ^ j.val) * symbol p z)
  have hi (i j : Fin n) : CircleIntegrable (f i j) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    unfold f
    fun_prop
  have he (z : ℂ) :
      (conj (wave x z) * wave x z) * symbol p z = ∑ i, ∑ j, f i j z := by
    simp only [wave, map_sum, map_mul, map_pow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [smul_eq_mul]
    ring
  simp_rw [he]
  have hsum (i : Fin n) : CircleIntegrable (fun z => ∑ j, f i j z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    unfold f
    fun_prop
  rw [Real.circleAverage_fun_sum (fun i _ => hsum i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.circleAverage_fun_sum (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [Real.circleAverage_fun_smul, symbol_moment hp]
  simp [triangle, smul_eq_mul, apply_ite Complex.ofReal]

lemma form_sector (hp : 0 < p) (hp' : p < 1) {n : ℕ} (x : Fin n → ℂ) :
    Real.cos (p * (π / 2)) * ‖form (triangle p n) x‖ ≤ (form (triangle p n) x).re := by
  let f := fun z => (conj (wave x z) * wave x z) * symbol p z
  let c := Real.cos (p * (π / 2))
  have hc : ContinuousOn (symbol p) (sphere 0 1) :=
    (symbol_regular hp).continuousOn.mono (by
      rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact sphere_subset_closedBall)
  have hf : ContinuousOn f (sphere 0 1) := by unfold f wave; fun_prop
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [form_average hp]
  change c * ‖circleAverage f 0 1‖ ≤ reCLM (circleAverage f 0 1)
  apply (mul_le_mul_of_nonneg_left Real.norm_circleAverage_le_circleAverage_norm hc0).trans
  rw [← reCLM.circleAverage_comp_comm (hf.circleIntegrable zero_le_one), ← smul_eq_mul,
    ← Real.circleAverage_fun_smul]
  apply Real.circleAverage_mono
    (show CircleIntegrable (fun z => c • ‖f z‖) 0 1 from
      ((continuousOn_const (c := c)).smul hf.norm).circleIntegrable zero_le_one)
    ((reCLM.continuous.comp_continuousOn hf).circleIntegrable zero_le_one)
  intro z hz
  change c * ‖f z‖ ≤ (f z).re
  unfold f
  rw [mul_comm (conj _), Complex.mul_conj', ← Complex.ofReal_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.re_ofReal_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (symbol_sector hp hp' (by simpa using hz)) (sq_nonneg _)

end LongTails.Proofs.Fractional
