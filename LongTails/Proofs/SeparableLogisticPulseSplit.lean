import LongTails.Proofs.SeparableLogisticRankWindow
import LongTails.Proofs.SeparableLogisticPulsePriceCount
import LongTails.Proofs.SeparableLogisticBinomialCount

namespace LongTails.Proofs.SeparableLogisticPulseSplit

open SeparableLogisticBinomialCount

lemma count (A : ℕ → ℝ) (N : ℕ) {d m U V : ℝ} (dp : 0<d) (du : d≤1/128)
    (mp : 0<m) (up : 0≤U) (vp : 0≤V) (start : m≤A 1) (zero : A 0=0) (mono : Monotone A)
    (spread : ∀ k j, j<k → k≤N → 2*A k≤3*A (j+1) →
      (∀ i, i≤j → A (i+1)-A i≤(1-16*d)*A (j+1)) → (k:ℝ)≤j+U)
    (pulse : ∀ k i, i<k → k≤N → A k≤2*A (i+1) → (k:ℝ)≤ i+V)
    (positive : 1≤N) :
    (N:ℝ)≤1+max U V+U*(Real.log (A N/m)/Real.log (3/2))+V*(Real.log (A N/m)/Real.log (1/(16*d))) := by
  have denom : 0<16*d := by positivity
  have bp : 1<1/(16*d) := (one_lt_div denom).mpr (by linarith only [du])
  apply SeparableLogisticPulsePriceCount.count A N mp bp (by norm_num : (1:ℝ)<3/2) up vp start mono _ positive
  intro k two kn
  have pos := mp.trans_le (start.trans (mono (by omega : 1≤k)))
  obtain ⟨j,jk,small,big⟩:=crossing A 0 k (by linarith only [pos] : 0<2*A k/3)
    (by simp only [Nat.zero_add,zero,sub_zero];linarith only [pos])
  simp only [Nat.zero_add,zero,sub_zero] at small big
  by_cases flat : ∀ i, i≤j → A (i+1)-A i≤(1-16*d)*A (j+1)
  · exact ⟨j,jk,Or.inl ⟨spread k j jk kn (by linarith only [big]) flat,Or.inr (by linarith only [small])⟩⟩
  push Not at flat
  obtain ⟨i,ij,giant⟩:=flat
  have ik:=ij.trans_lt jk
  have jp : 0≤A (j+1) := (by rw [zero] : 0≤A 0).trans (mono (Nat.zero_le _))
  have ip : 0≤A i := (by rw [zero] : 0≤A 0).trans (mono (Nat.zero_le _))
  have jK:=mono (show j+1≤k by omega)
  have iJ:=mono (show i+1≤j+1 by omega)
  have room : A k≤2*A (i+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right du jp,giant,big,ip,jp]
  refine ⟨i,ik,Or.inr ⟨pulse k i ik kn room,Or.inr ?_⟩⟩
  rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ denom]
  nlinarith only [giant,iJ,mul_le_mul_of_nonneg_left jK dp.le]

end LongTails.Proofs.SeparableLogisticPulseSplit
