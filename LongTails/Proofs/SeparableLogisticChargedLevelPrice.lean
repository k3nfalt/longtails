import LongTails.Algorithms.SeparableLogisticChargedLevelRate

namespace LongTails.Proofs.SeparableLogisticChargedLevelPrice

open LongTails.Algorithms.SeparableLogisticChargedLevelRate

lemma hockey (i : ℕ) : ∀ n : ℕ,(∑ j∈Finset.range n,(j+1+i).choose i)+1=(n+i+1).choose (i+1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.choose_succ_succ' (n+i+1) i
    rw [show n+1+i+1=n+i+1+1 by omega,show n+1+i=n+i+1 by omega]
    omega

lemma bound {V : ℕ → ℝ} {K : ℕ} {a b v R : ℝ} (hV : ∀ s,V s=v*R^s) (vn : 0≤v) (Rn : 0≤R)
    (an : 0≤a) (bn : 0≤b) (r : ℕ) : ∀ n : ℕ,
    1+cost V K a b r n≤(1+a)*v*(∑ i∈Finset.range (r+1),R^(r-i)*((n+i).choose i:ℝ))+
      ((K+4:ℕ)*(1+b)+2+a)*((n+r).choose r:ℝ) := by
  have c1 : 1≤((K+4:ℕ):ℝ)*(1+b)+2+a := by
    have : 0≤((K+4:ℕ):ℝ)*(1+b) := by positivity
    linarith only [this,an]
  have av : 0≤(1+a)*v := by positivity
  induction r with
  | zero =>
    intro n
    simp only [cost,zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero,pow_zero,
      Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    linarith only [av]
  | succ r ih =>
    intro n
    rw [cost,hV]
    have term (j : ℕ) (_ : j∈Finset.range n) := ih (j+1)
    have total := Finset.sum_le_sum term
    have e : (∑ j∈Finset.range n,((1+a)*v*(∑ i∈Finset.range (r+1),R^(r-i)*((j+1+i).choose i:ℝ))+
        ((K+4:ℕ)*(1+b)+2+a)*((j+1+r).choose r:ℝ)))=
        (1+a)*v*(∑ i∈Finset.range (r+1),∑ j∈Finset.range n,R^(r-i)*((j+1+i).choose i:ℝ))+
        ((K+4:ℕ)*(1+b)+2+a)*(∑ j∈Finset.range n,((j+1+r).choose r:ℝ)) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm]
    rw [e] at total
    have hk (i : ℕ) : (∑ j∈Finset.range n,((j+1+i).choose i:ℝ))+1=((n+i+1).choose (i+1):ℝ) := by
      exact_mod_cast hockey i n
    have inner : (∑ i∈Finset.range (r+1),∑ j∈Finset.range n,R^(r-i)*((j+1+i).choose i:ℝ))≤
        ∑ i∈Finset.range (r+1),R^(r+1-(i+1))*((n+(i+1)).choose (i+1):ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.mul_sum,Nat.add_sub_add_right,show n+(i+1)=n+i+1 by omega]
      exact mul_le_mul_of_nonneg_left (by linarith only [hk i]) (pow_nonneg Rn _)
    have split : (∑ i∈Finset.range (r+1+1),R^(r+1-i)*((n+i).choose i:ℝ))=
        (∑ i∈Finset.range (r+1),R^(r+1-(i+1))*((n+(i+1)).choose (i+1):ℝ))+R^(r+1) := by
      rw [Finset.sum_range_succ']
      simp
    rw [split]
    have last := hk r
    rw [show n+r+1=n+(r+1) by omega] at last
    have m1 := mul_le_mul_of_nonneg_left inner av
    nlinarith only [total,m1,last,c1]

end LongTails.Proofs.SeparableLogisticChargedLevelPrice
