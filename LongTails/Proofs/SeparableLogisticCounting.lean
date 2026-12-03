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

def confined (touch : ℕ → Finset ι) (A : Finset ι) (s l : ℕ) : Prop :=
  ∀ t < l, touch (s + t) ⊆ A

lemma interval_count (touch : ℕ → Finset ι) (N H : ℕ) (hH : 0 < H)
    (hone : ∀ (A : Finset ι) (s : ℕ), A.card = 1 → s + 2 ≤ N → ¬ confined touch A s 2)
    (hmiss : ∀ (A : Finset ι) (s l : ℕ), 0 < l → s + H * l ≤ N →
      confined touch A s (H * l) → 2 ≤ A.card →
      ∃ k < H, ∃ i ∈ A, ∀ j < l, i ∉ touch (s + k * l + j))
    (r : ℕ) (A : Finset ι) (s : ℕ) (hA : A.card = r + 1)
    (hs : s + 2 * H ^ r ≤ N) : ¬ confined touch A s (2 * H ^ r) := by
  induction r generalizing s A with
  | zero =>
    simp only [pow_zero, mul_one] at hs ⊢
    exact hone A s hA hs
  | succ r ih =>
    let l := 2 * H ^ r
    have hl : 0 < l := by dsimp [l]; positivity
    have he : 2 * H ^ (r + 1) = H * l := by dsimp [l]; ring
    rw [he] at hs ⊢
    intro hconf
    obtain ⟨k, hk, i, hi, hskip⟩ := hmiss A s l hl hs hconf (by omega)
    have hk' : k * l + l ≤ H * l := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right l (Nat.succ_le_of_lt hk)
    apply ih (A.erase i) (s + k * l) (by rw [Finset.card_erase_of_mem hi, hA]; omega)
      (show s + k * l + l ≤ N by omega)
    intro j hj x hx
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hskip j hj (e ▸ hx), ?_⟩
    apply hconf (k * l + j) (by change j < l at hj; omega)
    simpa [Nat.add_assoc] using hx

end LongTails.Proofs.SeparableLogisticCounting
