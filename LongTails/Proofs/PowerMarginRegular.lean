import LongTails.Proofs.PowerMarginMellin

open Real

namespace LongTails.Proofs.PowerMarginRegular

open PowerMarginMellin

variable {γ a : ℝ}

noncomputable def scale (a γ t : ℝ) := (t^2+γ^2)^(-a)

lemma alt (hγ : 0 < γ) (a t : ℝ) :
    scale a γ t = (√(t^2+γ^2))^(1-2*a) / √(t^2+γ^2) := by
  have hh : 0 < t^2+γ^2 := by positivity
  rw [scale, ← rpow_sub_one (by positivity : √(t^2+γ^2) ≠ 0),
    show 1-2*a-1=(↑(2:ℕ):ℝ)*(-a) by push_cast; ring,Real.rpow_natCast_mul (sqrt_nonneg _) 2 (-a),
    Real.sq_sqrt hh.le]

lemma approx (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : 0 ≤ 1-2*a) (t : ℝ) :
    |t| * scale a γ t ≤ |t|^(1-2*a) ∧
    |t|^(1-2*a) ≤ |t| * scale a γ t + γ^(1-2*a) := by
  let b := 1-2*a
  let r := √(t^2+γ^2)
  have hr : 0 < r := by unfold r; positivity
  have ht : |t| ≤ r := le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg γ])
  have hg : γ ≤ r := le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  have hu : r ≤ |t|+γ := by
    unfold r
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_abs t,abs_nonneg t]⟩
  have h {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) : x*(r^b/r) ≤ x^b := by
    have hb : 0 ≤ b := ha'
    have hb' : b ≤ 1 := by unfold b; linarith
    have he := Real.self_le_rpow_of_le_one (div_nonneg hx hr.le)
      ((div_le_one hr).mpr hxr) hb'
    rw [Real.div_rpow hx hr.le] at he
    calc
      _ = x/r*r^b := by ring
      _ ≤ x^b/r^b*r^b := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  rw [alt hγ]
  refine ⟨h (abs_nonneg t) ht,?_⟩
  calc
    _ ≤ r^b := Real.rpow_le_rpow (abs_nonneg _) ht ha'
    _ = r * (r^b/r) := by field_simp
    _ ≤ (|t|+γ)*(r^b/r) := by gcongr
    _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (h hγ.le hg)

lemma slope (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ) :
    |first a γ t| ≤ 3 * scale a γ t := by
  have hp : 0 < t^2+γ^2 := by positivity
  have hr : 0 < (t^2+γ^2)^(-a) := by positivity
  rw [first,scale,rpow_sub_one hp.ne',abs_le]
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg t),sq_nonneg t,sq_nonneg γ]
  · exact (sub_le_self _ (by positivity)).trans (by linarith)

lemma curve (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ) :
    |t| * |second a γ t| ≤ 14 * scale a γ t := by
  let r := t^2+γ^2
  have hp : 0 < r := by unfold r; positivity
  have hg : t^2 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hr : 0 < r^(-a) := by positivity
  rw [second,scale,show -a-2= -a-1-1 by ring,rpow_sub_one hp.ne',rpow_sub_one hp.ne',rpow_sub_one hp.ne']
  refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg t)) ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ a+1 by positivity),
    abs_of_pos (show 0 < (r^(-a)/r) from by positivity),
    abs_of_pos (show 0 < r^(-a)/r/r from by positivity)]
  norm_num
  have he : a*t^2 ≤ r := (mul_le_of_le_one_left (sq_nonneg t) ha').trans hg
  have hf : a*(a+1) * t^4 ≤ 2*r^2 := by
    have hh : a*(a+1) ≤ 2 := by nlinarith
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact mul_le_mul hh (pow_le_pow_left₀ (sq_nonneg t) hg 2) (by positivity) (by norm_num)
  change |t| * (6*a*|t| * (r^(-a)/r) + 4*a*(a+1)*|t|^3*(r^(-a)/r/r)) ≤ 14*r^(-a)
  rw [show |t| * (6*a*|t| * (r^(-a)/r) + 4*a*(a+1)*|t|^3*(r^(-a)/r/r)) =
    6*(a*t^2/r)*r^(-a) + 4*(a*(a+1)*t^4/r^2)*r^(-a) by
      have ht : t^4 = |t|^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
      rw [ht,← sq_abs t]
      field_simp]
  nlinarith only [mul_le_mul_of_nonneg_right (div_le_one_of_le₀ he hp.le) hr.le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hp)).mpr hf) hr.le]

end LongTails.Proofs.PowerMarginRegular
