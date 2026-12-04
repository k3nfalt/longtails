import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousCharge
noncomputable section
open scoped Classical
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarChunks SeparableLogisticScalarSelection SeparableLogisticScalarReceipt
abbrev Policy (J N:ℕ):=Bool×Mask J N
def keep {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (O:∀t:Fin N,Optimizer a t.val) (C:ℝ) (p:Policy J N) (t:Fin N) : Prop:=
  if p.1 then good a (O t).v cap Q t p.2 C else easy (O t) C
lemma selection {N J:ℕ} (jp:0<J) (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (O:∀t:Fin N,Optimizer a t.val)
    {C:ℝ} (room:8388608*(J:ℝ)≤C):
    ∃s:Policy J N,∃I:Finset ℕ,I⊆Finset.range N ∧ (N:ℝ)≤4*I.card ∧
      ∀t∈I,∀ht:t<N,keep a cap Q O C s ⟨t,ht⟩ := by
  classical
  let P:=keep a cap Q O C
  have base (t:Fin N):(Fintype.card (Policy J N):ℝ)≤4*(∑s:Policy J N,if P s t then (1:ℝ) else 0):=by
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_prod_type,Fintype.sum_bool]
    have positive:0≤∑s:Mask J N,if P (true,s) t then (1:ℝ) else 0:=Finset.sum_nonneg (fun i _=>ite_nonneg zero_le_one le_rfl)
    by_cases e:easy (O t) C
    · have pass:(∑s:Mask J N,if P (false,s) t then (1:ℝ) else 0)=(Fintype.card (Mask J N):ℝ):=by simp [P,keep,e]
      rw [pass];linarith only [positive,Nat.cast_nonneg (Fintype.card (Mask J N)) (α:=ℝ)]
    · have fail:(∑s:Mask J N,if P (false,s) t then (1:ℝ) else 0)=0:=by simp [P,keep,e]
      rw [fail]
      have hit:=success jp a cap Q t (O t) room e
      change (Fintype.card (Mask J N):ℝ)≤2*(∑s:Mask J N,if P (true,s) t then (1:ℝ) else 0) at hit
      linarith only [hit]
  obtain ⟨s,hs⟩:=choose_many P 4 base
  let F:=Finset.univ.filter (P s)
  let I:=F.map Fin.valEmbedding
  refine ⟨s,I,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hi
    exact Finset.mem_range.mpr j.isLt
  · simpa only [I,F,Finset.card_map,Fintype.card_fin] using hs
  · intro t ht h
    obtain ⟨j,hj,eq⟩:=Finset.mem_map.mp ht
    have id:j=⟨t,h⟩:=Fin.ext eq
    exact id ▸ (Finset.mem_filter.mp hj).2
end LogisticRenewal.Simultaneous
end
