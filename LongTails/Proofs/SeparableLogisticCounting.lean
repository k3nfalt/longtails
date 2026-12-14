import LongTails.Proofs.SeparableLogisticMass

namespace LongTails.Proofs.SeparableLogisticCounting

lemma small_block {S : ℕ → ℝ} {c m : ℝ} {K : ℕ}
    (hc : 0 ≤ c) (hmono : Monotone S) (hfirst : m ≤ S 1)
    (hlast : S (K + 1) < (1 + c) ^ K * m) :
    ∃ j < K, S (j + 2) - S (j + 1) < c * S (j + 2) := by
  by_contra! h
  have grow (j : ℕ) (hj : j ≤ K) : (1 + c) ^ j * m ≤ S (j + 1) := by
    induction j with
    | zero => simpa using hfirst
    | succ j ih =>
      have hi := ih (by omega)
      have hstep := h j (by omega)
      have hm := mul_le_mul_of_nonneg_left (hmono (show j + 1 ≤ j + 2 by omega)) hc
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 + c by linarith)]
  exact (not_lt_of_ge (grow K le_rfl)) hlast

variable {ι : Type*} [DecidableEq ι]

end LongTails.Proofs.SeparableLogisticCounting
