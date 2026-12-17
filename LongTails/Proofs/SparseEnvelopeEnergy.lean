import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SparseEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def radius (a : ℝ) (c z : E) : ℝ := ‖z‖ ^ 2 - a * ‖c - z‖ ^ 2

noncomputable def energy (t a F : ℝ) (c x z : E) : ℝ :=
  2 * F + radius a c z + t / 16 * ‖x - z‖ ^ 2

lemma pair_bound (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith

lemma prox_mix {t : ℝ} {x y z' x' G : E} {F H F' Q : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x' = (1 - t) • x + t • z')
    (h0 : H ≤ ⟪G, y⟫) (h1 : H + ⟪G, x - y⟫ ≤ F)
    (h2 : F' ≤ H + ⟪G, x' - y⟫ + Q) :
    2 * F' ≤ (1 - t) * (2 * F) + 2 * t * ⟪G, z'⟫ + 2 * Q := by
  rw [hx, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right] at h2
  rw [inner_sub_right] at h1
  linarith only [h2, mul_le_mul_of_nonneg_left h0 ht,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1)]

lemma momentum_identity (t : ℝ) (z G e : E) :
    let w := z - t • (z + e + G)
    ‖w‖ ^ 2 + 2 * t * ⟪G, w⟫ =
      (1 - t) * ‖z‖ ^ 2 + t * ‖e‖ ^ 2 - t * (1 - t) * ‖z + e‖ ^ 2 -
        t ^ 2 * ‖G‖ ^ 2 := by
  dsimp
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_sub_right, inner_add_right, inner_add_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm G z,
    real_inner_comm G e]
  ring

lemma reply_identity (t : ℝ) (c z r : E) :
    t * ‖c - z + r‖ ^ 2 = ‖c - (z - t • r)‖ ^ 2 -
      (1 - t) * ‖c - z‖ ^ 2 + t * (1 - t) * ‖r‖ ^ 2 := by
  rw [show c - (z - t • r) = c - z + t • r by abel, norm_add_sq_real, norm_add_sq_real,
    real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma filter_cost {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (d r : E) :
    t / 16 * ‖(1 - t) • (d + t • r)‖ ^ 2 ≤
      (1 - t) * (t / 16 * ‖d‖ ^ 2) - t ^ 2 / 64 * ‖d‖ ^ 2 +
        t ^ 2 / 8 * ‖r‖ ^ 2 := by
  have hy : 2 * ⟪d, r⟫ ≤ ‖d‖ ^ 2 / 2 + 2 * ‖r‖ ^ 2 := by
    have h := sq_nonneg ‖d - (2 : ℝ) • r‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at h
    linarith
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hd : (1 - t) - (1 - t) ^ 2 / 2 ≥ 1 / 4 := by nlinarith
  have hr : (1 - t) ^ 2 * (2 + t) ≤ 2 := by
    nlinarith [mul_nonneg ht (show 0 ≤ 3 - t ^ 2 by nlinarith)]
  linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (t * (1 - t))),
    mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖)),
    mul_le_mul_of_nonneg_right hr (mul_nonneg (sq_nonneg t) (sq_nonneg ‖r‖))]

lemma energy_arithmetic {t a b q d r G h Y C : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (ha : 0 ≤ a) (hat : a ≤ t / 32) (_hb : 0 ≤ b) (hbt : b ≤ t / 32)
    (hqt : q * t ^ 2 ≤ 1 / 256)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hG : 0 ≤ G) (hh : 0 ≤ h)
    (hY : 0 ≤ Y) (hYr : Y ≤ 2 * (r + d)) (hrG : r ≤ 2 * (h + G)) :
    q * t ^ 4 * Y + t * (a * ((1 - t) * r) + b * (2 * (C + G))) -
      t * (1 - t) * h - t ^ 2 * G - t ^ 2 / 64 * d + t ^ 2 / 8 * r ≤
        2 * t * b * C := by
  have h1 := mul_le_mul_of_nonneg_right hqt (mul_nonneg (sq_nonneg t) hY)
  have h2 := mul_le_mul_of_nonneg_left hYr (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left hrG (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_right hat (mul_nonneg ht.le hr)
  have h5 := mul_le_mul_of_nonneg_right hbt (mul_nonneg ht.le hG)
  have h6 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg ht.le hh)
  linarith only [h1, h2, h3, h4, h5, h6,
    mul_nonneg (sq_nonneg t) (mul_nonneg ha hr),
    mul_nonneg (sq_nonneg t) hd, mul_nonneg (sq_nonneg t) hG,
    mul_nonneg (sq_nonneg t) hh, mul_nonneg ht.le hh]

lemma energy_step {t a b q F H F' : ℝ} {x y z z' x' G e c : E}
    (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (ha : 0 ≤ a) (hat : a ≤ t / 32) (hb : 0 ≤ b) (hbt : b ≤ t / 32)
    (hqt : q * t ^ 2 ≤ 1 / 256)
    (hy : (1 + t) • y = x + t • z)
    (hz : z' = z - t • (z + e + G))
    (hx : x' = (1 - t) • x + t • z')
    (h0 : H ≤ ⟪G, y⟫) (h1 : H + ⟪G, x - y⟫ ≤ F)
    (h2 : F' ≤ H + ⟪G, x' - y⟫ + q / 2 * ‖x' - y‖ ^ 2)
    (he : ‖e‖ ^ 2 ≤ a * ‖c + G + e‖ ^ 2 + b * ‖c + G‖ ^ 2) :
    energy t a F' c x' z' ≤
      (1 - t) * energy t a F c x z + 2 * t * b * ‖c‖ ^ 2 := by
  let r := z + e + G
  have hr : z' = z - t • r := hz
  have hyz : (1 + t) • (y - z) = x - z := by rw [smul_sub, hy]; module
  have hdy : ‖y - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [← hyz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have hdiff : x' - y = -(t ^ 2) • (r + (y - z)) := by
    rw [hx, hr]
    have h : x = (1 + t) • y - t • z := by rw [hy]; abel
    rw [h]
    module
  have hn : ‖x' - y‖ ^ 2 = t ^ 4 * ‖r + (y - z)‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hD := filter_cost ht.le ht1 (x - z) r
  rw [show (1 - t) • (x - z + t • r) = x' - z' by rw [hx, hr]; module] at hD
  have hM := momentum_identity t z G e
  dsimp only at hM
  rw [← hz] at hM
  have hR := reply_identity t c z r
  rw [← hr, show c - z + r = c + G + e by dsimp [r]; abel] at hR
  have hF := prox_mix ht.le (by linarith) hx h0 h1 h2
  rw [hn] at hF
  have hA := energy_arithmetic (C := ‖c‖ ^ 2) ht ht1 ha hat hb hbt hqt
    (sq_nonneg ‖x - z‖) (sq_nonneg ‖r‖) (sq_nonneg ‖G‖) (sq_nonneg ‖z + e‖)
    (sq_nonneg ‖r + (y - z)‖) (by linarith only [pair_bound r (y - z), hdy])
    (pair_bound (z + e) G)
  have hE := mul_le_mul_of_nonneg_left he ht.le
  have hC := mul_le_mul_of_nonneg_left (pair_bound c G) (mul_nonneg ht.le hb)
  have hB := congrArg (fun u : ℝ => a * u) hR
  unfold energy radius
  linarith only [hD, hM, hF, hA, hE, hC, hB]

end LongTails.Proofs.SparseEnvelope
