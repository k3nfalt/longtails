import LongTails.Proofs.SeparableLogisticScalarCoverage
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarCoverage SeparableLogisticScalarChunks SeparableLogisticScalarTails
noncomputable def bucket {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J) (i:Fin N) : Fin J :=
  let h:=bin (cap i i.isLt).1 (cap i i.isLt).2
  ⟨Classical.choose h,(Classical.choose_spec h).1⟩
lemma bucket_mem {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J) (i:Fin N) :
    (2:ℝ)^(bucket a cap i).val≤a i ∧ a i<2*(2:ℝ)^(bucket a cap i).val:= (Classical.choose_spec (bin (cap i i.isLt).1 (cap i i.isLt).2)).2
noncomputable def light {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:ℕ) (k:Fin J) : Finset ℕ := by
  classical exact (used (Q k) t).filter (fun i=>∃l:i<N,bucket a cap ⟨i,l⟩=k ∧ a i*v i<4)
lemma coverLight {N t J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J) (tN:t≤N)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (i:ℕ) (it:i<t) :
    4≤a i*v i ∨ (∃k:Fin J,i∈light a v cap Q t k) ∨ (∃k:Fin J,i∈lastSmall a v t k) ∨
      ∃j:Fin t,∃k:Fin J,i∈barrierTail a t (j,k.val) := by
  classical
  by_cases hot:4≤a i*v i
  · exact Or.inl hot
  have hi:=it.trans_le tN
  let l:=bucket a cap ⟨i,hi⟩
  have raw:=bucket_mem a cap ⟨i,hi⟩
  have own:=inside (Q l) hi
  rcases classify a (by positivity : 0<(2:ℝ)^l.val) (fun z hz=>zero_le_one.trans (cap z hz).1) (Q l) own.1 own.2 it tN raw with good|last|⟨j,jt,large,mem⟩
  · exact Or.inr (Or.inl ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr it,good⟩,hi,rfl,lt_of_not_ge hot⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l,Finset.mem_filter.mpr ⟨last,le_of_not_ge hot⟩⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨⟨j,jt⟩,l,?_⟩))
    simpa only [barrierTail,ite_eq_left large] using mem

lemma harvestLight {N t J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J) (tN:t≤N)
    (vn:∀i,0≤v i) (vm:Monotone v) (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) :
    let w:=fun i=>(a i*v i)^2
    (7/8:ℝ)*(∑i∈Finset.range t,w i)≤
      (∑i∈(Finset.range t).filter (fun i=>4≤a i*v i),w i)+(∑k,∑i∈light a v cap Q t k,w i)+24576*J := by
  classical
  intro w
  let P:Unit ⊕ (Fin J ⊕ (Fin J ⊕ (Fin t×Fin J)))→Finset ℕ
    | .inl _=>(Finset.range t).filter (fun i=>4≤a i*v i)
    | .inr (.inl k)=>light a v cap Q t k
    | .inr (.inr (.inl k))=>lastSmall a v t k
    | .inr (.inr (.inr (j,k)))=>barrierTail a t (j,k.val)
  have cov:=counting (Finset.range t) P w (fun i=>sq_nonneg _) (fun i hi=>by
    obtain h|⟨k,h⟩|⟨k,h⟩|⟨j,k,h⟩:=coverLight a v cap tN Q i (Finset.mem_range.mp hi)
    · exact ⟨.inl (),Finset.mem_filter.mpr ⟨hi,h⟩⟩
    · exact ⟨.inr (.inl k),h⟩
    · exact ⟨.inr (.inr (.inl k)),h⟩
    · exact ⟨.inr (.inr (.inr (j,k))),h⟩)
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,P] at cov
  have last:(∑k:Fin J,∑i∈lastSmall a v t k,w i)≤24576*J := by
    have z:=Finset.sum_le_sum (s:=Finset.univ) (fun (k:Fin J) _=>terminal a v t (by positivity : 0<(2:ℝ)^k.val)
      (fun i h=>zero_le_one.trans (cap _ (h.trans_le tN)).1) vn)
    simpa [lastSmall,w,mul_comm] using z
  have bar (j:Fin t):(∑k:Fin J,∑i∈barrierTail a t (j,k.val),w i)≤w j/8 := by
    rw [Fin.sum_univ_eq_sum_range (fun k=>∑i∈barrierTail a t (j,k),w i) J]
    have splitting (k:ℕ):(∑i∈barrierTail a t (j,k),w i)=(if 256*(2:ℝ)^k<a j then ∑i∈tail a j ((2:ℝ)^k),w i else 0):=by
      unfold barrierTail;split <;>simp
    simp_rw [splitting]
    simpa only [Finset.sum_filter,w] using barrier a v j J (fun i h=>zero_le_one.trans (cap _ (h.trans (j.isLt.trans_le tN))).1) vn vm
  have tot:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bar j)
  rw [←Finset.sum_div,Fin.sum_univ_eq_sum_range w] at tot
  linarith only [cov,last,tot]

end LogisticRenewal.Simultaneous
