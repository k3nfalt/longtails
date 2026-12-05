import LongTails.Proofs.SeparableLogisticIsotonic.CoarseRep
namespace LogisticRenewal.Motif
noncomputable section
variable {I B : Type*} [Fintype I] [Fintype B] [Nonempty I] [Nonempty B] [DecidableEq B]

def bin (label : I→B) (b:B) := Finset.univ.filter (fun i=>label i=b)

lemma select (label : I→B) (len : I→ℕ) :
    ∃j:I, (∑i,len i) ≤ Fintype.card B*(bin label (label j)).card*len j ∧
      ∀i∈bin label (label j),len i≤len j :=by
  classical
  let fee (b:B):=∑i∈bin label b,len i
  obtain ⟨b,_,maxb⟩:=Finset.exists_mem_eq_sup (s:=Finset.univ) Finset.univ_nonempty fee
  have le b' : fee b'≤fee b:=by rw [←maxb]; exact Finset.le_sup (b:=b') (Finset.mem_univ _)
  have spent : (∑i,len i)=∑b,fee b:=by
    dsimp only [fee,bin];exact (Finset.sum_fiberwise_of_maps_to (fun _ _=>Finset.mem_univ _ ) len).symm
  have total : (∑i,len i)≤Fintype.card B*fee b:=by
    rw [spent];simpa using Finset.sum_le_sum (s:=Finset.univ) (fun b' _=>le b')
  by_cases good : (bin label b).Nonempty
  · obtain ⟨j,member,top⟩:=Finset.exists_mem_eq_sup (bin label b) good len
    have jeq:label j=b:=(Finset.mem_filter.mp member).2
    have bound i (hi:i∈bin label b):len i≤len j:=by rw [←top];exact Finset.le_sup hi
    have price : fee b≤(bin label b).card*len j:=by simpa [fee] using Finset.sum_le_sum (s:=bin label b) bound
    refine ⟨j,?_,?_⟩ <;> rw [jeq]
    · simpa only [mul_assoc] using total.trans (Nat.mul_le_mul_left (Fintype.card B) price)
    · exact bound
  · obtain ⟨j,_,top⟩:=Finset.exists_mem_eq_sup (s:=Finset.univ) Finset.univ_nonempty len
    have empty:=Finset.not_nonempty_iff_eq_empty.mp good
    have zero:fee b=0:=by simp [fee,empty]
    rw [zero,mul_zero] at total
    exact ⟨j,total.trans (Nat.zero_le _),fun i _=>by rw [←top];exact Finset.le_sup (Finset.mem_univ i)⟩

lemma few_short {I : Type*} [Fintype I] (spend mass : I→ℝ) {Z B : ℝ}
    (cheap : ∀i,mass i^2≤Z*spend i) (zn : 0≤Z)
    (limited : (∑i,spend i)≤B) :
    (∑i,mass i)^2≤(Fintype.card I:ℝ)*Z*B:=by
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _=>(1:ℝ)) mass
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at cs
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cheap i);rw [←Finset.mul_sum] at q
  have z:=(mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (Fintype.card I))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left limited zn) (Nat.cast_nonneg (Fintype.card I)))
  simpa only [mul_assoc] using cs.trans z
end
end LogisticRenewal.Motif
