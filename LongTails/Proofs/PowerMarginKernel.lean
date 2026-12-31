import LongTails.Proofs.PowerMarginMellin

open Real

namespace LongTails.Proofs.PowerMarginKernel

open PowerMarginMellin

noncomputable def gain (w : ℝ) := 1 + 1/√w

noncomputable def bell (w b y : ℝ) :=
  wave (w⁻¹^2 / b^2) y / b^3

variable {w b σ : ℝ}

lemma radial (z : ℝ) : (1+z^2)*(z*exp (-(z^2)))^2 ≤ 1 := by
  rw [mul_pow,exp_neg,inv_pow,← div_eq_mul_inv,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul]
  have h : 1+z^2 ≤ exp (z^2) := by linarith [add_one_le_exp (z^2)]
  exact mul_le_mul h (by linarith) (sq_nonneg _) (exp_pos _).le |>.trans_eq (sq _).symm

lemma align (hw : 0 < w) (hb : 0 < b) (y : ℝ) :
    bell w b y = (w/b^2)*((y/w/b)*exp (-((y/w/b)^2))) := by
  have he : w⁻¹^2 / b^2 * y^2 = (y/w/b)^2 := by field_simp
  rw [bell,wave,he]
  field_simp

lemma width (hw : 0 < w) (hb : 0 < b) (hl : 1/2 ≤ b) (hu : b ≤ 1) (y : ℝ) :
    (1+(y/w)^2)*(bell w b y)^2 ≤ 16*w^2 := by
  let z := y/w/b
  have h : (y/w)^2 ≤ z^2 := by
    unfold z
    rw [div_pow (y/w) b,le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hb.le hu)
  have he : w/b^2 ≤ 4*w := by
    rw [div_le_iff₀ (by positivity),mul_comm 4,mul_assoc]
    exact le_mul_of_one_le_right hw.le (by nlinarith)
  rw [align hw hb,mul_pow,mul_left_comm]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) he 2)
    ((mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (sq_nonneg _)).trans (radial z))
    (by positivity) (by positivity)).trans_eq ?_
  ring

lemma narrow (hw : 0 < w) (hu : w ≤ 2) : gain w ^ 2 * w ≤ 6 := by
  have h := sq_sqrt hw.le
  have hh : 0 < √w := by positivity
  have he : gain w ^ 2 * w = (√w + 1)^2 := by
    unfold gain
    conv_lhs => rhs; rw [← h]
    rw [← mul_pow,add_mul,one_mul,one_div,inv_mul_cancel₀ hh.ne']
  rw [he]
  nlinarith [sq_nonneg (√w-1)]

lemma wide (hw : 0 < w) (h : 0 < σ) (hσ : σ ≤ 2) (ht : σ ≤ w) :
    gain w ^ 2 * σ ≤ 6 := by
  have hg : gain w ≤ gain σ := by
    unfold gain
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt ht))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold gain; positivity) hg 2)
    h.le).trans (narrow h hσ)

lemma displaced (hw : 0 < w) (hu : w ≤ 2) (h : |σ| ≤ w) (t z : ℝ) :
    t^2+|t| ≤ 8*w*(1+((t+σ*z)/w)^2)*(1+z^2) := by
  let y := (t+σ*z)/w
  have he : t = w*y-σ*z := by unfold y; field_simp; ring
  have hs : (σ*z)^2 ≤ (w*z)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)
  have hx : t^2 ≤ w^2*(2*y^2+2*z^2) := by
    rw [he]
    nlinarith only [hs,sq_nonneg (w*y+σ*z)]
  have ht : |t| ≤ w*(1+y^2+z^2) := by
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hw]
    have hy : |y| + |z| ≤ 1+y^2+z^2 := by
      nlinarith [sq_abs y,sq_abs z,sq_nonneg (|y|-1/2),sq_nonneg (|z|-1/2)]
    nlinarith only [mul_le_mul_of_nonneg_left hy hw.le,mul_le_mul_of_nonneg_right h (abs_nonneg z)]
  change _ ≤ 8*w*(1+y^2)*(1+z^2)
  have hy := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hw.le)
    (by positivity : 0 ≤ 2*y^2+2*z^2)
  nlinarith only [hx,ht,hy,hw,mul_nonneg hw.le (sq_nonneg y),mul_nonneg hw.le (sq_nonneg z),
    mul_nonneg hw.le (mul_nonneg (sq_nonneg y) (sq_nonneg z))]

end LongTails.Proofs.PowerMarginKernel
