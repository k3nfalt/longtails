import LongTails.Proofs.SeparableLogisticCellPrefix

namespace LongTails.Proofs.SeparableLogisticCellWeights

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix

noncomputable def headWeight (k : ℕ → ℕ) (t : ℕ) : ℝ := if left k t=t then 1 else 0

lemma head_le (k : ℕ → ℕ) (t : ℕ) : headWeight k t≤1 := by unfold headWeight; split <;> norm_num
lemma head_nonneg (k : ℕ → ℕ) (t : ℕ) : 0≤headWeight k t := by unfold headWeight; split <;> norm_num

lemma heads (k : ℕ → ℕ) (hk : Monotone k) (s l : ℕ) :
    accum (fun i => headWeight k (s+i)) l ≤ 1+accum (fun i => jump k (s+i)) l := by
  cases l with
  | zero => simp [accum]
  | succ l =>
    have h (i : ℕ) : headWeight k (s+(i+1))=jump k (s+i) := by
      rw [Nat.add_succ,headWeight,starts hk (s+i),jump]
      by_cases h : k (s+i)=k (s+i+1)
      · simp only [ite_eq_left h]
        have hn : left k (s+i)≠s+i+1 := by have := left_le k (s+i); omega
        rw [ite_eq_right hn]
      · simp [h]
    change (∑ i ∈ Finset.range (l+1),headWeight k (s+i)) ≤ _
    rw [Finset.sum_range_succ',accum_succ]
    simp_rw [h]
    have hp : 0≤jump k (s+l) := by unfold jump; split <;> norm_num
    simp only [Nat.add_zero]
    unfold accum
    linarith only [hp,head_le k s]

lemma abel_bound (k : ℕ → ℕ) (hk : Monotone k) (v f : ℕ → ℝ) {θ : ℝ} (hf : ∀ t,0≤f t)
    (hmono : ∀ t,k t=k (t+1) → f (t+1)≤f t) {T : ℕ}
    (hlocal : ∀ t<T,accum v (t+1)-accum v (left k t) ≤ θ) :
    accum (fun i => f i*v i) T ≤ θ*accum (fun i => f i*headWeight k i) T := by
  let R := fun t => θ*(1-headWeight k t)-(accum v t-accum v (left k t))
  suffices H : ∀ t,t≤T → 0≤R t ∧ accum (fun i => f i*v i) t+f t*R t ≤
      θ*accum (fun i => f i*headWeight k i) t by
    obtain ⟨h₀,hh⟩ := H T le_rfl
    linarith only [hh,mul_nonneg (hf T) h₀]
  intro t; induction t with
  | zero =>
    have h : left k 0=0 := Nat.eq_zero_of_le_zero (left_le k 0)
    simp [R,headWeight,h,accum]
  | succ t ih =>
    intro ht
    obtain ⟨_,hi⟩ := ih (by omega)
    let r := θ-(accum v (t+1)-accum v (left k t))
    have hr : 0≤r := sub_nonneg.mpr (hlocal t (by omega))
    have he : r=R t+θ*headWeight k t-v t := by
      dsimp only [r,R]; rw [accum_succ]; ring
    have hnext : 0≤R (t+1) ∧ f (t+1)*R (t+1)≤f t*r := by
      by_cases h : k t=k (t+1)
      · have hs := same_left h
        have hn : left k (t+1)≠t+1 := by rw [← hs]; have := left_le k t; omega
        have hR : R (t+1)=r := by
          dsimp only [R,r,headWeight]; rw [ite_eq_right hn,sub_zero,mul_one,← hs]
        rw [hR]; exact ⟨hr,mul_le_mul_of_nonneg_right (hmono t h) hr⟩
      · have hs : left k (t+1)=t+1 := by rw [starts hk t,ite_eq_right h]
        have hR : R (t+1)=0 := by simp [R,headWeight,hs]
        rw [hR,mul_zero]; exact ⟨le_rfl,mul_nonneg (hf t) hr⟩
    refine ⟨hnext.1,?_⟩
    rw [accum_succ,accum_succ]
    nlinarith only [hi,hnext.2,congrArg (fun x => f t*x) he]

end LongTails.Proofs.SeparableLogisticCellWeights
