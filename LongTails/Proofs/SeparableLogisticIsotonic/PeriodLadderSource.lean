import LongTails.Proofs.SeparableLogisticIsotonic.PeriodFine
noncomputable section
namespace LogisticRenewal.Motif.Ladder
open LogisticRenewal.Thermal
structure Core (n j:ℕ) (F Q U C:ℝ) where
  f : ℕ→ℝ
  N : ℕ
  length : n≤N+1
  size : N+1≤(n+1)*(j+1)
  low : ∀i,1/2≤f i
  high : ∀i,f i≤U
  next : ∀i,f (i+1)≤2*Q*f i
  mass : ∑i∈Finset.range (N+1),f i=4*F
  last : 2*(∑i∈Finset.range N,f i)≤f N
  major : 2*F≤f N
  fee : tests f (pulseEnergy f (fun _=>1)) 0 (N+1) (C+4)

lemma liftLimit {n J:ℕ} {F Q U C P:ℝ} (a:ℕ→ℝ) (ap:∀i,1≤a i ∧ a i≤U) (q:16≤Q)
    (uf:U<Q^(J+1)) (limit:(C+1)/(cut Q)^2≤P+4) (fp:0<F)
    (middle:(∑i∈Finset.range n,a i)=F) (terminal:a n=3*F)
    (src:tests a (fun i=>(a i)^2) 0 (n+1) C):
    Nonempty (Core n J F Q U P):=by
  classical
  have qp:0<Q:=by linarith
  have q2:2≤Q:=by linarith
  have kk (i:ℕ):∃k≤J,Q^k≤a i ∧ a i<Q^(k+1):=choose q2 (ap i).1 (ap i).2 uf
  choose k hk sk using kk
  let N:=ends (widths k) n+k n
  have len:ends (widths k) (n+1)=N+1:=by rw [Thermal.next];simp [N,widths,Nat.add_assoc]
  let f:=word Q a k
  have alt:=alternate q2 a (fun i=>(ap i).1) k sk
  have m:∑i∈Finset.range (N+1),f i=4*F:=by
    rw [←len,mass Q qp,Finset.sum_range_succ,middle,terminal];ring
  have l:2*(∑i∈Finset.range N,f i)≤f N:=last q fp a k n terminal middle
  have nn:= (increasing (widths k) (fun _=>Nat.succ_pos _)).id_le (n+1)
  have upper:ends (widths k) (n+1)≤(n+1)*(J+1):=by
    have cmp:=Finset.sum_le_sum (s:=Finset.range (n+1)) (fun j _=>Nat.succ_le_succ (hk j))
    simpa only [ends,widths,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,Nat.succ_eq_add_one] using cmp
  refine ⟨⟨f,N,(Nat.le_succ n).trans (nn.trans_eq len),len.symm.le.trans upper,alt.1,fun i=>(alt.2.2 i).trans (ap _).2,alt.2.1,m,l,?_,?_⟩⟩
  · rw [Finset.sum_range_succ] at m;linarith only [m,l,fp]
  · intro t ht v vp vm
    have test:=cert q2 a (fun i=>zero_lt_one.trans_le (ap i).1) k (n+1)
     (by simpa only [tests,Nat.zero_add] using src) t (ht.trans_eq len.symm) v vp vm
    have zp:0<cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q]
    have adj:=(le_div_iff₀ (sq_pos_of_pos zp)).mpr (by simpa only [mul_comm ((cut Q)^2)] using test)
    simpa only [pulseEnergy,Nat.zero_add,mul_one,f] using adj.trans limit
lemma lift {n J:ℕ} {F Q U C:ℝ} (a:ℕ→ℝ) (ap:∀i,1≤a i ∧ a i≤U) (q:16≤Q)
    (uf:U<Q^(J+1)) (cq:C≤Q) (cn:0≤C) (fp:0<F)
    (middle:(∑i∈Finset.range n,a i)=F) (terminal:a n=3*F)
    (src:tests a (fun i=>(a i)^2) 0 (n+1) C):
    Nonempty (Core n J F Q U C):=liftLimit a ap q uf (axis_price q cn cq) fp middle terminal src
end LogisticRenewal.Motif.Ladder
end
