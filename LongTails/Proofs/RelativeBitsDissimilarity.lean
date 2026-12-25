import LongTails.Proofs.RelativeBitsClient

open InnerProductSpace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBitsDissimilarity

open LongTails.Setups.RelativeGradientBits
open RelativeBitsChannels RelativeBitsGeometry RelativeBitsCounting RelativeBitsMask
open RelativeBitsGate RelativeBitsTuning RelativeBitsClient BitBudgetHard
open BitBudgetInstance BitBudgetLowerBound BitBudgetLeaves

variable {d m N n : ℕ} (p : Params) (X : Block d) (Y : Block m)
  (U : Split p.d d m) (w : Signs X) (v : Signs Y)

lemma before (h : Sized p X 0 N) (x : Space d) (hx : score X w x < 1 / 2) :
    X.a / (3 * X.s) ≤ ‖gradient (obj X (dataOf X w)) x‖ := by
  have ht := h.ht
  have hdim := h.hd
  have hu : ∀ j, j < X.T → nsq (blockSet (layout d) j) ((inst (layout d) X.T w).u j) = 1 := by
    intro j hj
    rw [inst_u _ _ w hj]
    refine nsq_uvec _ ?_ _
    have hp : 0 < 512 * (Nat.log 2 d + 2) := by omega
    refine hp.trans_le (block_card hp ?_)
    nlinarith only [hdim, Nat.mul_le_mul_right (512 * (Nat.log 2 d + 2)) hj,
      Nat.zero_le (X.T * (Nat.log 2 d + 2))]
  exact hard_large (inst_ok _ _ w) hu h.ha h.hs _ _ ⟨X.T - 1, by omega, hx⟩

lemma perturb (hρ : 0 < p.ρ) (h : Fit p X Y U n N) (x : Space d) (y : Space m) :
    ‖(p.ρ * residual Y v y) • gradient (gate X w) x‖ ^ 2 +
      p.ρ * ‖gate X w x • gradient (residual Y v) y‖ ^ 2 ≤
      2 * p.ρ * (10000 * (Y.a / Y.s)) ^ 2 := by
  have hx := h.hx.hs
  have hy := h.hy.hs
  have ha := h.hy.ha
  have hb : ‖gradient (gate X w) x‖ ≤ 50 / X.s := by
    apply grad_bound (gate_jet X w) x (by positivity)
    intro δ
    exact (gate_bounds X w hx x δ).2.1.trans_eq (by ring)
  have hm : ‖gradient (residual Y v) y‖ ≤ 10000 * (Y.a / Y.s) := by
    apply grad_bound (residual_jet Y v) y (by positivity)
    intro δ
    exact (residual_bounds Y v ha hy y δ).2.1.trans_eq (by ring)
  have hl : ‖(p.ρ * residual Y v y) • gradient (gate X w) x‖ ≤
      p.ρ * (67 * Y.a) * (50 / X.s) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (residual_bounds Y v ha hy y 0).1 hρ.le)
      hb (norm_nonneg _) (by positivity)
  have hr : ‖gate X w x • gradient (residual Y v) y‖ ≤ 10000 * (Y.a / Y.s) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gate_bounds X w hx x 0).1).trans hm
  have hk : (p.ρ * (67 * Y.a) * (50 / X.s)) ^ 2 ≤ p.ρ * (10000 * (Y.a / Y.s)) ^ 2 := by
    field_simp
    nlinarith only [h.scale, sq_nonneg X.s]
  linarith only [(pow_le_pow_left₀ (norm_nonneg _) hl 2).trans hk,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) hρ.le]

lemma relative (hρ : 0 < p.ρ) (hu : p.ρ ≤ 1 / 2) (h : Fit p X Y U n N) (x : Point p) :
    ‖gradient (localLoss p X Y U w v) x - gradient (loss X Y p U (dataOf X w) (dataOf Y v)) x‖ ^ 2 ≤
      (1 - p.ρ) * ‖gradient (loss X Y p U (dataOf X w) (dataOf Y v)) x‖ ^ 2 := by
  rw [grad_local, grad]
  apply mask U hρ hu
  rcases lt_or_ge (score X w (left U x)) (1 / 2) with hl | hl
  · have h1 := before p X w h.hx _ hl
    have h2 := pow_le_pow_left₀ (div_nonneg h.hx.ha.le (mul_nonneg (by norm_num) h.hx.hs.le)) h1 2
    linarith only [perturb p X Y U w v hρ h (left U x) (right U x), h.hidden.trans h2,
      mul_le_mul_of_nonneg_right hu (sq_nonneg ‖gradient (obj X (dataOf X w)) (left U x)‖)]
  · obtain ⟨hc, hg⟩ := opened X w _ hl
    simp only [hc, hg, smul_zero, zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)

end LongTails.Proofs.RelativeBitsDissimilarity
