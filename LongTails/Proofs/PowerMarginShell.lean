import LongTails.Proofs.PowerMarginHistory
import LongTails.Proofs.GatedEscapeGaussian
import LongTails.Proofs.GaussianVariationalMoments

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginShell

open EuclideanGridNet PowerMarginMatrix PowerMarginWindows PowerMarginResidual

variable {n : ℕ}

lemma inward : (∫ g, exp (-‖g‖ ^ 2 / 2) ∂stdGaussian (Point n)) = (√(1/2))^n := by
  have hp (x : ℝ) : gaussianPDFReal 0 1 x * exp (-x ^ 2 / 2) =
      (√(2 * π))⁻¹ * exp (-1 * x ^ 2) := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hv : (∫ x, exp (-x^2/2) ∂gaussianReal 0 1) = √(1/2) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    simp_rw [hp]
    rw [integral_const_mul,integral_gaussian,div_one,← div_eq_inv_mul,
      ← Real.sqrt_div pi_pos.le]
    congr 1
    field_simp
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hm : Measurable (fun x : Fin n → ℝ => ∑ i, x i • b i) := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,integral_map hm.aemeasurable (by fun_prop)]
  have he (x : Fin n → ℝ) : exp (-‖∑ i, x i • b i‖^2 / 2) = ∏ i, exp (-(x i)^2/2) := by
    have hn : ‖∑ i, x i • b i‖^2 = ∑ i, x i ^ 2 := by
      rw [← b.sum_sq_inner_right (∑ i, x i • b i)]
      congr 1; funext j
      rw [inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      simp
    rw [hn, ← Finset.sum_neg_distrib,Finset.sum_div,exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => exp (-x^2 / 2))]
  simp [hv]

noncomputable def width (n : ℕ) := (2 * √n)⁻¹

lemma width_pos (hn : 0 < n) : 0 < width n := by unfold width; positivity

lemma norm_tail (hn : 0 < n) :
    (stdGaussian (Point n)).real {g | 1 < ‖width n • g‖} ≤ 1/4 := by
  have h := GatedEscapeGaussian.norm_sq_tail (E := Point n) 4 (by norm_num)
  rw [← integral_indicator_one (measurableSet_lt measurable_const (by fun_prop))]
  refine le_trans ?_ h
  simp only [finrank_euclideanSpace_fin]
  let S := {g : Point n | 4 * (n:ℝ) < ‖g‖ ^ 2}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  change _ ≤ ∫ g, S.indicator (1 : Point n → ℝ) g ∂stdGaussian (Point n)
  rw [integral_indicator_one hm,integral_indicator_one (measurableSet_lt measurable_const (by fun_prop))]
  refine measureReal_mono ?_
  intro g hg
  change 1 < ‖width n • g‖ at hg
  rw [norm_smul,Real.norm_of_nonneg (width_pos hn).le,width,lt_inv_mul_iff₀ (by positivity)] at hg
  change 4 * (n:ℝ) < ‖g‖^2
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sqrt_nonneg (n:ℝ)]

lemma prior (hn : 100 ≤ n) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/64) :
    ∃ (k : ℕ) (a : Fin k → Point n) (w : Fin k → ℝ),
      (∀ i, ‖a i‖ ∈ Set.Icc (1/3:ℝ) 1) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ∈ Set.Icc (1/2:ℝ) 1 ∧
      ∀ (t : Fin k → ℝ) (g : Point n → ℝ), Integrable g (stdGaussian (Point n)) → (∀ x, 0 ≤ g x) →
        (∀ i x, ‖width n • x - a i‖ < τ → t i ≤ g x) →
        (∑ i, w i * t i) ≤ ∫ x, g x ∂stdGaussian (Point n) := by
  have hn' : 0 < n := by omega
  obtain ⟨k,a,w,ha,hw,h₁,h⟩ := discretize (fun x : Point n => width n • x)
    (by fun_prop) ht (norm_tail hn')
  let s := fun i => 1/3 ≤ ‖a i‖
  let : DecidablePred s := fun i => inferInstanceAs (Decidable (1/3 ≤ ‖a i‖))
  let b := LongTails.Algorithms.HeavyTailedEnergyProbe.initialVector (fun _ : Fin n => false)
  have hb : ‖b‖ = 1 := LongTails.Proofs.HeavyTailedProbeGeometry.initialVector_norm hn' _
  refine ⟨k, fun i => if s i then a i else b,fun i => if s i then w i else 0, ?_,?_,?_,?_⟩
  · intro i
    dsimp only
    split
    next hi => exact ⟨hi,ha i⟩
    next => rw [hb]; norm_num
  · intro i
    dsimp only
    split
    · exact hw i
    · exact le_rfl
  · let G := fun g : Point n => exp ((n:ℝ)/4) * exp (-‖g‖^2/2)
    have hi : Integrable G (stdGaussian (Point n)) := by
      refine (Integrable.of_bound (μ := stdGaussian (Point n)) (f := fun g : Point n => exp (-‖g‖^2/2)) (by fun_prop) 1 (ae_of_all _ fun g => ?_)).const_mul (exp ((n:ℝ)/4))
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖g‖])
    have hm := h (fun i => if s i then 0 else 1) G hi (fun g => by unfold G; positivity)
    have hsmall : (∑ i, w i * (if s i then 0 else 1)) ≤ 1/4 := by
      refine le_trans (hm ?_) ?_
      · intro i x hx
        split
        · unfold G; positivity
        next hs =>
          have hu : ‖width n • x‖ ≤ 7/20 := by
            have h' : ‖a i‖ < 1/3 := not_le.mp hs
            linarith [norm_sub_norm_le (width n • x) (a i)]
          rw [norm_smul,Real.norm_of_nonneg (width_pos hn').le,width,inv_mul_le_iff₀ (by positivity)] at hu
          unfold G
          rw [← exp_add,one_le_exp_iff]
          nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),norm_nonneg x]
      · unfold G
        rw [integral_const_mul,inward,show (n:ℝ)/4 = n * ((1:ℝ)/4) by ring,exp_nat_mul,← mul_pow]
        have h₀ : exp (1/4) * √(1/2) ≤ 24/25 := by
          have h' := add_one_le_exp (-(1/4))
          rw [exp_neg,le_inv_comm₀ (by norm_num) (by positivity)] at h'
          have he : exp (1/4) ≤ 4/3 := by linarith
          exact (mul_le_mul he (show √(1/2) ≤ 18/25 by
            exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by positivity) (by norm_num)).trans (by norm_num)
        exact (pow_le_pow_left₀ (by positivity) h₀ n).trans
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num))
    have he : (∑ i, (if s i then w i else 0)) + (∑ i, w i * (if s i then 0 else 1)) = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp
    exact ⟨by linarith only [he,h₁.1,hsmall], (Finset.sum_le_sum (fun i _ => by split <;> simp [hw i])).trans h₁.2⟩
  · intro t g hi hg hc
    simpa [mul_ite,ite_mul] using h (fun i => if s i then t i else 0) g hi hg
      (fun i x hx => by
        split
        next hs => exact hc i x (by simpa only [ite_eq_left hs] using hx)
        next => exact hg x)

end LongTails.Proofs.PowerMarginShell
