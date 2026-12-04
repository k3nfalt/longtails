import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousEnergy
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarEnergy SeparableLogisticScalarChunks SeparableLogisticScalarCoverage SeparableLogisticScalarLottery
lemma actual_gain {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (s:Mask J N) (t:ℕ) (ht:t≤N) :
    3/4*gain 0 (weight a v cap Q t) s≤∑i∈Finset.range t,(1-1/coeff a cap Q s i)*(a i*v i)^2:=by
  classical
  let E:=markedSet a v cap Q t
  let f:=fun (p:Sites J N) (i:ℕ)=>if i∈E p ∧ s p=0 then (a i*v i)^2 else 0
  have data p i (h:i∈E p): i<t ∧ ∃hn:i<N,bucket a cap ⟨i,hn⟩=p.1 ∧ label (Q p.1) i=p.2 ∧ usable (Q p.1) i t:=by
    obtain ⟨hl,ll⟩:=Finset.mem_filter.mp (show i∈markedSet a v cap Q t p from h)
    obtain ⟨hu,hn,binEq,_⟩:=Finset.mem_filter.mp (show i∈light a v cap Q t p.1 from hl)
    obtain ⟨it,u⟩:=Finset.mem_filter.mp (show i∈used (Q p.1) t from hu)
    exact ⟨Finset.mem_range.mp it,hn,binEq,ll,u⟩
  have expand (p:Sites J N):(if s p=0 then weight a v cap Q t p else 0)=∑i∈Finset.range t,f p i:=by
    by_cases yes:s p=0
    · simp only [f,yes,and_true,ite_true,←Finset.sum_filter]
      have eq:(Finset.range t).filter (fun i=>i∈E p)=E p:=by ext i;simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_of_imp (fun h=> (data p i h).1)]
      rw [eq];rfl
    · simp [f,yes]
  unfold gain
  simp_rw [expand];rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i it
  have hn: i<N:=(Finset.mem_range.mp it).trans_le ht
  let k:=bucket a cap ⟨i,hn⟩
  let p:Sites J N:=(k,label (Q k) i)
  have unique q (h:i∈E q):p=q:=by
    obtain ⟨_,_,eq,lab,_⟩:=data q i h
    apply Prod.ext
    · exact eq
    · change label (Q (bucket a cap ⟨i,hn⟩)) i=q.2
      rw [eq,lab]
  have onlyP:(∑q,f q i)=f p i:=Finset.sum_eq_single p
    (fun q _ ne=>by
      have bad:i∉E q:=fun h=>ne (unique q h).symm
      simp [f,bad])
    (fun no=>False.elim (no (Finset.mem_univ _)))
  rw [onlyP];unfold f;split
  · rename_i h
    have u:= (data p i h.1).2
    obtain ⟨_,_,_,ready⟩:=u
    have usableFull:usable (Q k) i N:=⟨ready.1,ready.2.1.trans ht,ready.2.2⟩
    have cm:coins s k (label (Q k) i)=true:=by simpa only [coins,decide_eq_true_eq] using h.2
    have eq:coeff a cap Q s i=4:=by rw [coeff,dite_eq_left hn];change factor (Q k) (coins s k) i=4;rw [factor,ite_eq_left ⟨cm,usableFull⟩]
    rw [eq];norm_num
  · rw [mul_zero]
    apply mul_nonneg _ (sq_nonneg _)
    have e:=coeff_ge a cap Q s i
    exact sub_nonneg.mpr (by simpa only [one_div_one] using (one_div_le_one_div_of_le zero_lt_one e))
end LogisticRenewal.Simultaneous
