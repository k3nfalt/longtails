import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.TunedSeparatorOscillation

namespace LongTails.Proofs.SeparableLogisticOscillation

export LongTails.Proofs.TunedSeparatorOscillation (next trace_at common_failure)

lemma trace {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (K : ℕ) (hy : y 0 = 1 / 2)
    (hH : ∀ j < 3 * K, |H j| ≤ 1 / 32)
    (hs : ∀ j < 3 * K, y (j + 1) = next k (H j) (y j)) :
    ∀ j ≤ 3 * K, 3 / 16 ≤ |y j| :=
  fun j hj => trace_at hk H y j hy (fun i hi => hH i (hi.trans_le hj))
    (fun i hi => hs i (hi.trans_le hj))

end LongTails.Proofs.SeparableLogisticOscillation
