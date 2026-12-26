import LongTails.Proofs.LogisticWordTurns
import Mathlib.Data.Nat.Choose.Sum

open Finset
namespace LongTails.Proofs.LogisticVisits

def records : ℕ → ℕ → Bool → Finset ℕ
  | 0, _, _ => {0}
  | d+1, M, shift => (range (M+1)).biUnion fun r =>
      (records d r (!shift)).image (fun x => if shift then 2^(M-r)*x else (M-r)+x)

lemma records_card (d M : ℕ) (shift : Bool) :
    (records d M shift).card ≤ (M+d).choose d := by
  induction d generalizing M shift with
  | zero => simp [records]
  | succ d ih =>
    rw [records,← Nat.add_assoc,← Nat.sum_range_add_choose]
    exact card_biUnion_le.trans (sum_le_sum (fun r _ => card_image_le.trans (ih r _)))

lemma records_zero (d M : ℕ) (shift : Bool) : 0 ∈ records d M shift := by
  induction d generalizing M shift with
  | zero => simp [records]
  | succ d ih =>
    rw [records]
    exact mem_biUnion.mpr ⟨M,by simp,mem_image.mpr ⟨0,ih M _,by simp⟩⟩

lemma record {B : Finset ℕ} {w : ℕ → ℕ} {n K M s : ℕ}
    (size : B.card ≤ n) (sub : ∀ i ∈ B, s ≤ i ∧ i ≤ K) (cost : ∑ i ∈ B,w i ≤ M) :
    (∑ i ∈ B, 2^(i-s)*w i) ∈ records (2*n) (K-s+M) true := by
  induction n generalizing B s M with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero size),sum_empty]
    exact records_zero ..
  | succ n ih =>
    rcases B.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty]; exact records_zero ..
    let i := B.min' ne
    have hi : i ∈ B := min'_mem _ _
    obtain ⟨si,ik⟩ := sub i hi
    rw [← add_sum_erase B w hi] at cost
    have rest := ih (B:=B.erase i) (s:=i) (M:=M-w i)
      (by rw [card_erase_of_mem hi]; omega)
      (fun j hj => ⟨min'_le _ _ (mem_erase.mp hj).2,(sub j (mem_erase.mp hj).2).2⟩)
      (by omega)
    rw [Nat.mul_succ,records]
    refine mem_biUnion.mpr ⟨K-i+M,mem_range.mpr (by omega),?_⟩
    rw [records]
    refine mem_image.mpr ⟨w i + ∑ j ∈ B.erase i, 2^(j-i)*w j,?_,?_⟩
    · exact mem_biUnion.mpr ⟨K-i+(M-w i),mem_range.mpr (by omega),mem_image.mpr
        ⟨_,rest,by simp only [Bool.not_true,Bool.false_eq_true,ite_false]; congr 1; omega⟩⟩
    · rw [← add_sum_erase B _ hi,ite_eq_left (rfl : true=true),show K-s+M-(K-i+M)=i-s by omega,mul_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      have ji : i ≤ j := min'_le _ _ (mem_erase.mp hj).2
      rw [← mul_assoc,← pow_add,show i-s+(j-i)=j-s by omega]

end LongTails.Proofs.LogisticVisits
