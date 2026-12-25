import LongTails.Proofs.SaddleCalibration
import LongTails.Proofs.SaddleWindow

namespace LongTails.Proofs.SaddleScaleFamily

open LongTails.Setups.EnvelopeSaddle EnvelopeScale SaddleWindow SaddleCalibration
open SaddleSimulation ThirdOrderAffineCalculus
open scoped RealInnerProductSpace Topology

noncomputable section

def length (p : Params) (i : ℕ) := 2 ^ (32 + 2 * i) * p.ε / p.δ

def test (p : Params) (e : Point p.toPublic) (r : ℝ) (x : Point p.toPublic) :=
  p.ε * r * RidgeJets.value φ e (r⁻¹ • x)

variable {p : Params} {e : Point p.toPublic} {r : ℝ}

lemma length_pos (hp : Shape p.toProfile) (i : ℕ) : 0 < length p i := by
  have := hp.grad
  have := hp.curv
  unfold length
  positivity

lemma separated (hp : Shape p.toProfile) {i j : ℕ} (h : i < j) :
    4 * length p i ≤ length p j := by
  have he := hp.grad
  have hd := hp.curv
  have h' := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show 32 + 2 * i + 2 ≤ 32 + 2 * j by omega)
  rw [pow_add] at h'
  unfold length
  rw [← mul_div_assoc, ← mul_assoc, mul_comm (4 : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he.le) hd.le

lemma gap_band (hp : Shape p.toProfile) (hK : 128 ≤ p.K) (i : Fin (p.K / 4)) :
    band p (16 * p.ε * length p i.val) := by
  have he := hp.grad
  have hd := hp.curv
  have hD : 0 < p.ε ^ 2 / p.δ := by positivity
  rw [show 16 * p.ε * length p i.val = p.ε ^ 2 / p.δ * 2 ^ (32 + 2 * i.val + 4) by
    unfold length
    rw [pow_add]
    ring]
  exact ⟨(central hp).1.trans (le_mul_of_one_le_right hD.le (one_le_pow₀ (by norm_num))),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hD.le⟩

lemma gradient_norm (hp : Shape p.toProfile) (he : ‖e‖ = 1) (hr : 0 < r)
    (x : Point p.toPublic) :
    ‖gradient (test p e r) x‖ = p.ε * |φ₁ ⟪e, r⁻¹ • x⟫| := by
  unfold test
  rw [scale_gradient (RidgeJets.smooth smooth e), RidgeJets.gradient_eq diff,
    mul_inv_cancel_right₀ hr.ne', norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_of_pos hp.grad, Real.norm_eq_abs]

lemma family_legal (hp : Shape p.toProfile) (he : ‖e‖ = 1) (hr : 0 < r)
    {c : ℝ} (hc : 0 < c) (hce : c * p.ℓ p.ε = 2 ^ 60 * p.ε / r ^ 2) :
    legal (instanceBounds p (16 * p.ε * r) c) (test p e r) (exactOracle (base p) (test p e r)) := by
  have hε := hp.grad
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl⟩
  · exact contDiff_const.mul ((RidgeJets.smooth smooth e).comp (show ContDiff ℝ 3 (fun y : Point p.toPublic => r⁻¹ • y) by fun_prop))
  · intro x
    change Point p.toPublic at x
    change ‖fderiv ℝ (fderiv ℝ (gradient (test p e r))) x‖ ≤ c * p.ℓ ‖gradient (test p e r) x‖
    rw [gradient_norm hp he hr]
    let z := ⟪e, r⁻¹ • x⟫
    have hh := RidgeJets.third_norm smooth diff diff₁ diff₂ e (r⁻¹ • x)
      (abs_nonneg _) he.le le_rfl
    unfold test
    rw [scale_third (RidgeJets.smooth smooth e)]
    refine (norm_smul_tensor_le (p.ε * r * r⁻¹ ^ 3)
      (fderiv ℝ (fderiv ℝ (gradient (RidgeJets.value φ e))) (r⁻¹ • x))).trans ?_
    rw [abs_of_pos (by positivity),
      show p.ε * r * (r⁻¹) ^ 3 = p.ε / r ^ 2 by field_simp]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ p.ε / r ^ 2)).trans
    obtain ⟨h,h₁ | h₁⟩ := control z
    · change p.ε / r ^ 2 * |φ₃ z| ≤ c * p.ℓ (p.ε * |φ₁ z|)
      rw [h₁, abs_zero, mul_zero]
      have h₀ : 0 ≤ p.ε * |φ₁ z| := by positivity
      exact mul_nonneg hc.le (hp.nonneg.trans (hp.mono (show (0:ℝ) ∈ Set.Ici 0 by simp) h₀ h₀))
    calc
      _ ≤ p.ε / r ^ 2 * 2 ^ 60 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = c * p.ℓ p.ε := by rw [hce]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp.mono hε.le (by exact mul_nonneg hε.le (abs_nonneg _))
        (le_mul_of_one_le_right hε.le h₁)) hc.le
  · intro x
    change Point p.toPublic at x
    change test p e r 0 - test p e r x ≤ 16 * p.ε * r
    simp only [test, RidgeJets.value, smul_zero, inner_zero_right, (left (by norm_num : (0:ℝ) ≤ 3)).1]

    linarith [mul_le_mul_of_nonneg_left (floor_bound ⟪e, r⁻¹ • x⟫) (mul_pos hε hr).le]

lemma admissible (hp : Shape p.toProfile) (hB : 2 ^ 34 ≤ p.B) (hK : 128 ≤ p.K)
    (he : ‖e‖ = 1) (i : Fin (p.K / 4)) :
    spec.admissible p (test p e (length p i.val))
      (exactOracle (base p) (test p e (length p i.val))) := by
  let r := length p i.val
  let c := (2 ^ 60 * p.ε / r ^ 2) / p.ℓ p.ε
  let q := instanceBounds p (16 * p.ε * r) c
  have hε := hp.grad
  have hδ := hp.curv
  have hr : 0 < r := length_pos hp _
  have hℓ := hp.pos _ hε
  have hc : 0 < c := by unfold c; positivity
  have hce : c * p.ℓ p.ε = 2 ^ 60 * p.ε / r ^ 2 := div_mul_cancel₀ _ hℓ.ne'
  refine ⟨_, c, gap_band hp hK i, hc, ?_, family_legal hp he hr hc hce⟩
  have hq : Regular q := EnvelopeSearch.regular hp (by positivity) hc
  have hqr : p.ε * q.ℓ p.ε ≤ p.δ ^ 2 := by
    change p.ε * (c * p.ℓ p.ε) ≤ p.δ ^ 2
    rw [hce, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hs : (2 : ℝ) ^ 30 * p.ε ≤ p.δ * r := by
      unfold r length
      rw [mul_div_cancel₀ _ hδ.ne']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε.le
    linarith [pow_le_pow_left₀ (by positivity) hs 2]
  have ht : level q = p.ε := by
    apply min_eq_left
    by_contra! h
    have h' : root q < p.ε := h
    have h₀ := (root_spec hq).1
    have hu := mul_lt_mul_of_pos_right h' (hq.pos _ h₀)
    have hv := mul_le_mul_of_nonneg_left (hq.mono h₀.le hε.le h'.le) hε.le
    have hl : root q * q.ℓ (root q) = p.δ ^ 2 := (root_spec hq).2
    linarith
  have ht' : rate q = 2 ^ 30 / (r * p.ε) := by
    apply (sq_eq_sq₀ (rate_pos hq).le (by positivity)).mp
    have h := rate_sq hq
    rw [ht] at h
    change rate q ^ 2 * p.ε ^ 3 = c * p.ℓ p.ε at h
    rw [hce] at h
    field_simp at h ⊢
    linarith
  change 16 * p.ε * r * rate q ≤ p.B
  rw [ht', show 16 * p.ε * r * (2 ^ 30 / (r * p.ε)) = 2 ^ 34 by field_simp; ring]
  exact_mod_cast hB

end

end LongTails.Proofs.SaddleScaleFamily
