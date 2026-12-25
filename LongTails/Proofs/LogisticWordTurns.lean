import LongTails.Proofs.LogisticMissCounting
import Mathlib.Data.Finset.Powerset

open Finset
open LongTails.Proofs.SeparableLogisticBinomialCount
namespace LongTails.Proofs.LogisticVisits

def bits (P : Finset ℕ) := ∑ k ∈ P, 2^k

lemma bits_lt {P : Finset ℕ} {k : ℕ} (sub : P ⊆ range k) : bits P < 2^k := by
  have h : (∑ j ∈ range k, (2:ℕ)^j)+1=2^k := by
    clear sub
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; change (∑ j ∈ range k, (2:ℕ)^j)+2^k+1=2^k*2; omega
  have e : bits P ≤ ∑ j ∈ range k, (2:ℕ)^j := sum_le_sum_of_subset sub
  omega

lemma paths (S : ℕ → ℝ) {F : ℕ} (mono : Monotone S) {m : ℝ} (hm : 0 < m)
    (gap : ∀ i j, i < j → j ≤ F → m ≤ S j-S i)
    (k s l : ℕ) (hend : s+l ≤ F) (span : S (s+l)-S s < 2^k*m) :
    ∃ read : ℕ → ℕ, read 0=s ∧ ∀ t, s ≤ t → t ≤ s+l →
      ∃ P : Finset ℕ, P ⊆ range k ∧ (read (bits P)=t ∨ read (bits P)+1=t) ∧
        ∀ i ∈ P, ∃ a, a+1<t ∧ 2^i*m ≤ S t-S a ∧ S t-S a < 2^(i+1)*m := by
  induction k generalizing s l with
  | zero =>
    rw [pow_zero,one_mul] at span
    refine ⟨fun _ => s,rfl,fun t h b => ⟨∅,empty_subset _,.inl ?_,by simp⟩⟩
    exact le_antisymm h (le_of_not_gt (fun e => by linarith [gap s t e (by omega),mono b]))
  | succ k ih =>
    by_cases cut : 2^k*m ≤ S (s+l)-S s
    · obtain ⟨u,hu,lo,up⟩ := crossing S s l (by positivity : 0 < 2^k*m) cut
      obtain ⟨L,zL,hL⟩ := ih s u (by omega) lo
      obtain ⟨R,_,hR⟩ := ih (s+(u+1)) (l-(u+1)) (by omega) (by
        rw [show s+(u+1)+(l-(u+1)) = s+l by omega]
        rw [pow_succ] at span; linarith)
      let f := fun a : ℕ => if a < 2^k then L a else R (a-2^k)
      have z : f 0 = s := by simp [f,zL]
      refine ⟨f,z,fun t a b => ?_⟩
      by_cases c : t ≤ s+u
      · obtain ⟨P,sub,val,w⟩ := hL t a c
        exact ⟨P,sub.trans (range_mono (by omega)),by simpa only [f,ite_eq_left (bits_lt sub)] using val,w⟩
      by_cases e : t=s+1
      · exact ⟨∅,empty_subset _,.inr (by simpa [bits,z] using e.symm),by simp⟩
      obtain ⟨P,sub,val,w⟩ := hR t (by omega) (by omega)
      have ne : k ∉ P := fun h => (lt_irrefl k) (mem_range.mp (sub h))
      refine ⟨insert k P,insert_subset (mem_range.mpr (by omega)) (sub.trans (range_mono
        (by omega))),?_,?_⟩
      · have eq : f (bits (insert k P)) = R (bits P) := by
          rw [bits,sum_insert ne]; change f (2^k+bits P) = _
          simp [f]
        rwa [eq]
      · intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact ⟨s,by omega,by linarith [mono (show s+(u+1) ≤ t by omega)],
            by linarith [mono b]⟩
        exact w i h
    · obtain ⟨f,z,h⟩ := ih s l hend (lt_of_not_ge cut)
      refine ⟨f,z,fun t a b => ?_⟩
      obtain ⟨P,sub,v,w⟩ := h t a b
      exact ⟨P,sub.trans (range_mono (by omega)),v,w⟩

end LongTails.Proofs.LogisticVisits
