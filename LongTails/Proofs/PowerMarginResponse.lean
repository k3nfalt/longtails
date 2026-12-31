import LongTails.Proofs.PowerMarginLogit
import LongTails.Proofs.PowerMarginRegular

open Real

namespace LongTails.Proofs.PowerMarginResponse

open PowerMarginMellin PowerMarginSpline PowerMarginLogit PowerMarginRegular

structure Model where
  a : ℝ
  γ : ℝ
  δ : ℝ
  ha : 0 ≤ a
  ha' : a ≤ 1/4
  hγ : 0 < γ
  hδ : 0 < δ

variable (m : Model) {y : ℝ}

noncomputable def arg (t : ℝ) := m.δ * core m.a m.γ t

noncomputable def bit (y t : ℝ) := chance y (arg m t)

noncomputable def direct (t : ℝ) := m.δ * first m.a m.γ t

noncomputable def raw (t : ℝ) := m.δ * second m.a m.γ t

noncomputable def grade (y t : ℝ) := score y (arg m t) * direct m t

noncomputable def hess (y t : ℝ) :=
  PowerMarginLogit.change y (arg m t) * direct m t ^ 2 + score y (arg m t) * raw m t

noncomputable def mag (t : ℝ) := m.δ * scale m.a m.γ t

lemma hp (t : ℝ) : 0 < mag m t := by
  have := m.hγ
  have := m.hδ
  unfold mag scale; positivity

lemma arg_eq (t : ℝ) : arg m t = t*mag m t := by unfold arg mag core scale; ring

lemma near (t : ℝ) :
    |arg m t| ≤ m.δ * |t|^(1-2*m.a) ∧
    m.δ * |t|^(1-2*m.a) ≤ |arg m t| + m.δ * m.γ^(1-2*m.a) := by
  obtain ⟨h₁,h₂⟩ := approx m.hγ m.ha (by linarith [m.ha']) t
  rw [arg_eq,abs_mul,abs_of_pos (hp m t),mag,mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left h₁ m.hδ.le,
    by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₂ m.hδ.le⟩

lemma arg_diff (t : ℝ) : HasDerivAt (arg m) (direct m t) t :=
  (core_diff m.hγ m.a t).const_mul m.δ

lemma direct_diff (t : ℝ) : HasDerivAt (direct m) (raw m t) t :=
  (first_diff m.hγ m.a t).const_mul m.δ

lemma bit_diff (hy : |y| = 1) (t : ℝ) :
    HasDerivAt (bit m y) (grade m y t * bit m y t) t := by
  simpa only [bit,grade,mul_right_comm] using!
    (prob_diff hy _).comp t (arg_diff m t)

lemma grade_diff (hy : |y| = 1) (t : ℝ) :
    HasDerivAt (grade m y) (hess m y t) t := by
  convert ((score_diff hy _).comp t (arg_diff m t)).mul (direct_diff m t) using 1
  · rfl
  unfold hess
  simp only [Function.comp_apply]
  ring

lemma smooth (hy : |y| = 1) : Continuous (hess m y) := by
  have ha := continuous_iff_continuousAt.mpr (fun t => (arg_diff m t).continuousAt)
  have hd := continuous_iff_continuousAt.mpr (fun t => (direct_diff m t).continuousAt)
  have hs := continuous_iff_continuousAt.mpr (fun t => (score_diff hy t).continuousAt)
  have hr : Continuous (raw m) := by
    have := m.hγ
    unfold raw second
    have hp (a : ℝ) : Continuous (fun t : ℝ => (t^2+m.γ^2)^a) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    exact continuous_const.mul ((Continuous.mul (by fun_prop) (hp _)).add
      (Continuous.mul (by fun_prop) (hp _)))
  exact ((PowerMarginLogit.cont hy |>.comp ha).mul (hd.pow 2)).add ((hs.comp ha).mul hr)

lemma direct_bound (t : ℝ) : |direct m t| ≤ 3 * mag m t := by
  rw [direct,abs_mul,abs_of_pos m.hδ,mag,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (PowerMarginRegular.slope m.hγ m.ha (by linarith [m.ha']) _) m.hδ.le

lemma grade_bound (hy : |y| = 1) (t : ℝ) : |grade m y t| ≤ 6*mag m t := by
  rw [grade,abs_mul]
  exact (mul_le_mul (small hy _) (direct_bound m t) (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

lemma error (hy : |y| = 1) (t : ℝ) :
    |hess m y t - y * raw m t| ≤ 512 * mag m t ^ 2 := by
  have h₁ : |t| * |raw m t| ≤ 14 * mag m t := by
    rw [raw,abs_mul,abs_of_pos m.hδ,mul_left_comm,mag,mul_left_comm 14]
    exact mul_le_mul_of_nonneg_left
      (curve m.hγ m.ha (by linarith [m.ha']) _) m.hδ.le
  rw [hess,add_sub_assoc,← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_mul]
  have h₂ := mul_le_mul (change_bound hy (arg m t))
    (pow_le_pow_left₀ (abs_nonneg _) (direct_bound m t) 2) (sq_nonneg _) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right (bias hy (arg m t)) (abs_nonneg (raw m t))
  rw [arg_eq,abs_mul,abs_of_pos (hp m t)] at h₃
  rw [arg_eq] at h₂ ⊢
  nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁ (hp m t).le,sq_nonneg (mag m t)]

end LongTails.Proofs.PowerMarginResponse
