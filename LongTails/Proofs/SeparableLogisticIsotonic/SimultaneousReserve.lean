import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousPlan
import LongTails.Proofs.SeparableLogisticScalarPlan
import LongTails.Proofs.SeparableLogisticScalarWord
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarReserve SeparableLogisticScalarReceipt SeparableLogisticScalarChunks SeparableLogisticScalarPlan SeparableLogisticScalarGrouping LogisticRenewal.Isotonic
lemma reserve {a:ℕ→ℝ} {N J:ℕ} {A C:ℝ} (jp:0<J) (ap:0<A) (ac:A<(2:ℝ)^J)
    (room:8388608*(J:ℝ)≤C) (word:ValidWord a N A C) :
    ∃L:ℕ,∃b:ℕ→ℝ,(N:ℝ)≤4*L ∧ (∑i∈Finset.range L,b i)≤2*(∑i∈Finset.range N,a i) ∧ ValidWord b L (2*A*C) (C-C/(128*J)) := by
  classical
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have jm:1≤(J:ℝ):=by exact_mod_cast jp
  have cp:0<C:=by linarith
  have cap i (hi:i<N):1≤a i ∧ a i<(2:ℝ)^J:=⟨(word.1 i hi).1,(word.1 i hi).2.trans_lt ac⟩
  let Q:=fun k:Fin J=>construct a N (b:=(2:ℝ)^k.val) (by positivity)
  let O:=fun t:Fin N=>optimizer a t (fun i hi=>(cap i (hi.trans t.isLt)).1)
  have old t:fee a (t:Fin N) (O t).v≤C:=word.2 t t.isLt.le _ (O t).low (O t).mono
  obtain ⟨s,I,sub,large,selected⟩:=selection jp a cap Q O room
  let f:=cuts I N
  obtain ⟨start,inc,endpt⟩:=stops I sub
  let v:=raw a J s.1
  let F:=fac a cap Q s
  let out j:=mass v (f j) (f (j+1))
  have head i (hi:i<N):1≤v i ∧ v i≤2*a i:=raw_size s.1 jp (cap i hi).1 (cap i hi).2
  have enough:C/(64*(J:ℝ))-C/(128*J)≥1 := by field_simp;nlinarith only [room]
  have top:0≤C-C/(128*J):=by
    have h:C/(128*J)≤C:=by rw [div_le_iff₀ (by positivity)];nlinarith only [mul_le_mul_of_nonneg_right jm cp.le,cp]
    linarith only [h]
  refine ⟨I.card,out,large,?_,?_,?_⟩
  · have last:f I.card≤N:=by
      cases eq:I.card with
      | zero=>exact Nat.zero_le _
      | succ k=>
        obtain ⟨t,ht,et⟩:=endpt k (by omega)
        change f (k+1)=t+1 at et
        have bound:=Finset.mem_range.mp (sub ht)
        omega
    change (∑j∈Finset.range I.card,∑i∈Finset.Ico (f j) (f (j+1)),v i)≤_
    rw [join f inc start]
    have z:=Finset.sum_le_sum (s:=Finset.range N) (fun i hi=>(head i (Finset.mem_range.mp hi)).2)
    rw [←Finset.mul_sum] at z
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono last) (fun i hi _=>zero_le_one.trans (head i (Finset.mem_range.mp hi)).1)).trans z
  · intro j hj
    obtain ⟨t,mem,endAt⟩:=endpt j hj
    have et:f (j+1)=t+1:=endAt
    have st:f j≤t:=by have lt:=inc (Nat.lt_succ_self j);change f j<f (j+1) at lt;omega
    have sn:t<N:=Finset.mem_range.mp (sub mem)
    have part:Finset.Ico (f j) (f (j+1))⊆Finset.range N:=fun i hi=>Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2;omega)
    have span:t∈Finset.Ico (f j) (f (j+1)):=Finset.mem_Ico.mpr ⟨st,by omega⟩
    have nneg i (h:i∈Finset.range N):0≤v i:=zero_le_one.trans (head i (Finset.mem_range.mp h)).1
    refine ⟨(head t sn).1.trans (Finset.single_le_sum (fun i hi=>nneg i (part hi)) span),?_⟩
    have sum:=Finset.sum_le_sum (s:=Finset.range N) (fun i hi=>(head i (Finset.mem_range.mp hi)).2)
    rw [←Finset.mul_sum] at sum
    exact (Finset.sum_le_sum_of_subset_of_nonneg part (fun i hi _=>nneg i hi)).trans
      (sum.trans ((mul_le_mul_of_nonneg_left (mass_budget ap word) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)))
  · apply compress v F f start inc I.card top
    · intro j hj
      obtain ⟨t,ht,endAt⟩:=endpt j hj
      have et:f (j+1)=t+1:=endAt
      have tn:t<N:=Finset.mem_range.mp (sub ht)
      have subend:f (j+1)≤N:=by omega
      rcases s with ⟨flag,p⟩
      cases flag with
      | false=>
        have nneg i (hi:i∈Finset.Ico (f j) (f (j+1))):0≤v i :=
          zero_le_one.trans (head i ((Finset.mem_Ico.mp hi).2.trans_le subend)).1
        have each i (hi:i∈Finset.Ico (f j) (f (j+1))):(v i)^2≤v i*out j := by
          exact (sq (v i)).le.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum nneg hi) (nneg i hi))
        have sum:=Finset.sum_le_sum each
        rw [←Finset.sum_mul] at sum
        change (∑i∈Finset.Ico (f j) (f (j+1)),1*(v i)^2)≤(out j)^2
        simp only [one_mul];exact sum.trans_eq (by change out j*out j=(out j)^2;ring)
      | true=>
        have guard i (hi:i∈I):safe Q i p := (selected i hi (Finset.mem_range.mp (sub hi))).1
        apply group a cap Q p subend ?_ ?_
        · cases j with
          | zero=>exact Or.inl start
          | succ j=>
            obtain ⟨u,um,eq⟩:=endpt j (by omega)
            change f (j+1)=u+1 at eq
            exact Or.inr (by rw [eq];exact guard u um)
        · rw [et];exact ⟨by omega,guard t ht⟩
    · intro j hj u un um
      obtain ⟨t,ht,endAt⟩:=endpt j hj
      have et:f (j+1)=t+1:=endAt
      let idx:Fin N:=⟨t,Finset.mem_range.mp (sub ht)⟩
      have d:=discountAll jp a cap Q O s idx cp (old idx) (selected t ht _) u un um
      have fr:1≤F t:=fac_ge a cap Q s t
      rw [et]
      exact (one_more fr u d).trans (by linarith only [enough])

end LogisticRenewal.Simultaneous
