import LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticLowBlocks

open SeparableLogisticTrajectory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma block (x : ι → E) (B : ℝ) (τ : ℝ) (K L : ℕ) (h : total x B (2+K*L)<K*τ) :
    ∃ s,2≤s ∧ s+L≤2+K*L ∧ ∀ v,s≤v → v<s+L → (∑ i,weight x B v i)≤τ := by
  by_contra! hno
  have spend (j : ℕ) (hj : j<K) : total x B (2+j*L)+τ≤total x B (2+(j+1)*L) := by
    obtain ⟨v,hs,he,hh⟩ := hno (2+j*L) (by omega) (by
      have hm := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hm; omega)
    have hl := total_mono x B hs
    have hu := total_mono x B (show v+1≤2+(j+1)*L by rw [Nat.add_mul]; omega)
    rw [total_succ] at hu
    linarith only [hh,hu,hl]
  have inc (j : ℕ) (hj : j≤K) : j*τ≤total x B (2+j*L) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,Nat.add_zero]
      exact Finset.sum_nonneg fun l _ => coeff_nonneg x B 2 l
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),spend j (by omega)]
  exact h.not_ge (inc K le_rfl)

lemma growth_length {A : ℕ → ℝ} {m r U : ℝ} {N : ℕ} (hm : 0<m) (hr : 1<r) (_hu : m≤U)
    (h₀ : m≤A 0) (hg : ∀ j,j<N → r*A j≤A (j+1)) (hN : A N≤U) :
    (N:ℝ)≤Real.log (U/m)/Real.log r := by
  have lo (j : ℕ) (hj : j≤N) : r^j*m≤A j := by
    induction j with
    | zero => simpa using h₀
    | succ j ih =>
      rw [pow_succ']; nlinarith only [mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans hr.le),hg j (by omega)]
  have up : r^N≤U/m := (le_div_iff₀ hm).mpr ((lo N le_rfl).trans hN)
  have hh := Real.log_le_log (pow_pos (zero_lt_one.trans hr) _) up
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos hr)).mpr hh

end LongTails.Proofs.SeparableLogisticLowBlocks
