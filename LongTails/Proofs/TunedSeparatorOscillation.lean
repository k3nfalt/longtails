import LongTails.Proofs.SeparableLogisticOscillation

namespace LongTails.Proofs.TunedSeparatorOscillation

noncomputable def tail (k x : ℝ) : ℝ :=
  SeparableLogisticOscillation.tail k x

lemma tail_anti {k x y : ℝ} (hk : 0 ≤ k) (h : x ≤ y) : tail k y ≤ tail k x :=
  SeparableLogisticOscillation.tail_anti hk h

lemma tails_compare {k l r C : ℝ} (h : C ≤ 1 + k * (r - l)) :
    C * tail k r ≤ tail k l :=
  SeparableLogisticOscillation.tails_compare h

lemma sigmoid_tail {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    tail k x / 2 ≤ Real.sigmoid (-(k * x)) ∧ Real.sigmoid (-(k * x)) ≤ tail k x :=
  SeparableLogisticOscillation.sigmoid_tail hk hx

noncomputable def drift (k H y : ℝ) : ℝ :=
  SeparableLogisticOscillation.drift k H y

noncomputable def next (k H y : ℝ) : ℝ :=
  SeparableLogisticOscillation.next k H y

lemma next_pos (k H y : ℝ) : next k H y = y - 1 + drift k H y :=
  SeparableLogisticOscillation.next_pos k H y

lemma next_neg (k H y : ℝ) : next k H (-y) = -y + 2 - drift k (-H) y :=
  SeparableLogisticOscillation.next_neg k H y

lemma drift_bounds {k H y : ℝ} (hk : 0 ≤ k) (hH : |H| ≤ 1 / 32) (hy : 3 / 16 ≤ y) :
    tail k (y + 1 / 32) / 2 ≤ drift k H y ∧ drift k H y ≤ 3 * tail k (y - 1 / 32) :=
  SeparableLogisticOscillation.drift_bounds hk hH hy

lemma drift_small {k H y : ℝ} (hk : 8192 ≤ k) (hH : |H| ≤ 1 / 32) (hy : 3 / 16 ≤ y) :
    0 ≤ drift k H y ∧ drift k H y ≤ 1 / 64 :=
  SeparableLogisticOscillation.drift_small hk hH hy

lemma cycle {k H₁ H₂ H₃ y : ℝ} (hk : 8192 ≤ k)
    (h₁ : |H₁| ≤ 1 / 32) (h₂ : |H₂| ≤ 1 / 32) (h₃ : |H₃| ≤ 1 / 32)
    (hlo : 1 / 4 ≤ y) (hhi : y ≤ 3 / 4) :
    let y₁ := next k H₁ y
    let y₂ := next k H₂ y₁
    let y₃ := next k H₃ y₂
    y₁ ≤ -(3 / 16) ∧ 3 / 16 ≤ y₂ ∧ 1 / 4 ≤ y₃ ∧ y₃ ≤ 3 / 4 :=
  SeparableLogisticOscillation.cycle hk h₁ h₂ h₃ hlo hhi

lemma trace {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (K : ℕ) (hy : y 0 = 1 / 2)
    (hH : ∀ j < 3 * K, |H j| ≤ 1 / 32)
    (hs : ∀ j < 3 * K, y (j + 1) = next k (H j) (y j)) :
    ∀ j ≤ 3 * K, 3 / 16 ≤ |y j| :=
  SeparableLogisticOscillation.trace hk H y K hy hH hs

end LongTails.Proofs.TunedSeparatorOscillation
