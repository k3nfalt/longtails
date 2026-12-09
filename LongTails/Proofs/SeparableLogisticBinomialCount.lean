import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticBinomialCount

def volume (k d : ℕ) := ∑ i ∈ Finset.range (d+1),k.choose i

lemma positive (k d : ℕ) : 1≤volume k d := by
  have h := Finset.single_le_sum (f:=fun i => k.choose i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0<d+1 by omega))
  simpa only [volume,Nat.choose_zero_right] using h

lemma pascal (k d : ℕ) : volume (k+1) (d+1)=volume k (d+1)+volume k d := by
  unfold volume
  rw [Finset.sum_range_succ' (fun i => (k+1).choose i) (d+1)]
  simp only [Nat.choose_succ_succ,Finset.sum_add_distrib,Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (fun i => k.choose i) (d+1),Nat.choose_zero_right]
  simp only [Nat.succ_eq_add_one]
  omega

lemma crossing (P : ℕ → ℝ) (s l : ℕ) {h : ℝ} (hp : 0<h) (he : h≤P (s+l)-P s) :
    ∃ j<l,P (s+j)-P s<h ∧ h≤P (s+(j+1))-P s := by
  classical
  have hex : ∃ j,h≤P (s+j)-P s := ⟨l,he⟩
  let k := Nat.find hex
  have hk : h≤P (s+k)-P s := Nat.find_spec hex
  have hk' : k≤l := Nat.find_min' hex he
  have hk₀ : k≠0 := by intro hz; rw [hz,Nat.add_zero,sub_self] at hk; linarith
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  refine ⟨j,by omega,lt_of_not_ge (Nat.find_min hex (show j<k by omega)),?_⟩
  simpa only [hj] using hk

end LongTails.Proofs.SeparableLogisticBinomialCount
