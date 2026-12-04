import LongTails.Proofs.SeparableLogisticIsotonic.PeriodFineSource
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodLadderSource
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOuterSize
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal LogisticRenewal.Period.Clock
variable {a:ℕ→ℝ} {T:ℕ} {A b c Q:ℝ} {J:ℕ}
structure Choice (a:ℕ→ℝ) (T J:ℕ) (A b c Q:ℝ) where
  F : ℝ
  P : ℝ
  U : ℝ
  fp : 1≤F
  smallF : F≤c*b
  paid : 0≤P ∧ P≤c
  G : Groups a b A (4*F) T
  nf : ℕ
  fine : Ladder.Core nf J F Q U (c-P)
  fees : tests G.p (pulseEnergy G.p G.d) 0 G.N (P+5)
  count : (G.N:ℝ)≤c*A/b+c*A/A
  doses : (∑i∈Finset.range G.N,G.p i)≤64*c*A
  sel : 0<Fintype.card (Active G.outerPick)
  warm : ∀j:Fin G.N,G.outerPick j=true → G.p j≤256*F^2
  duration : (T:ℝ)≤(2*(⌈c⌉₊+1)*(J+2)^2:ℕ)*(Fintype.card (Active G.outerPick):ℝ)*(fine.N+1)+
    c*A/b+c*b+Real.sqrt ((c*A/b)*(c*A))
  fineCap : U=max b (3*F)
  kept : (nf:ℝ)≤F

theorem choosePlan (b1:1≤b) (ba:b≤A) (q:16≤Q) (cq:c≤Q) (cn:0≤c)
    (small:max A (c*b)<(2:ℝ)^(J+1)) (finecap:max b (3*(c*b))<Q^(J+1))
    (bd:∀i<T,1≤a i ∧ a i≤A)
    (cert:∀j≤T,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range j,contact (a i*v i)≤c)
    (many:c*A/b+c*b+Real.sqrt ((c*A/b)*(c*A))<(T:ℝ)):
    Nonempty (Choice a T J A b c Q):=by
  classical
  let D:=divide a b T
  let U:=c*A
  have bp:=zero_lt_one.trans_le b1
  have nn (i:ℕ) (hi:i<T):0≤a i ∧ a i≤A:=⟨zero_le_one.trans (bd _ hi).1,(bd _ hi).2⟩
  have totalU:(∑i∈Finset.range T,a i)≤U:=Division.global c A (bp.trans_le ba) nn (cert _ le_rfl)
  have chop:=D.chop (W:=1) bp ba (by norm_num) cn bd cert (u:=c*A) le_rfl
  have conv:(∑j:Fin D.J,((D.kept 1 j:ℕ):ℝ))=↑(∑j:Fin D.J,D.kept 1 j):=by norm_cast
  change (T:ℝ)≤(∑j:Fin D.J,((D.kept 1 j:ℕ):ℝ))+c*A/b+c*b+Real.sqrt ((c*A/b)*1*(c*A)) at chop
  simp only [mul_one,conv] at chop
  have positive:0<∑j:Fin D.J,D.kept 1 j:=by
    by_contra! z
    have eq:∑j:Fin D.J,D.kept 1 j=0:=by omega
    rw [eq,Nat.cast_zero,zero_add] at chop
    exact many.not_ge chop
  have smallF(j:Fin D.J):D.F j≤c*b:=Division.local_sum bp ba cn nn cert (D.index j.isLt).le (fun i hi=>(D.small _ j.isLt i hi).le)
  have range(j:Fin D.J):0≤D.fee j ∧ D.fee j≤c:=past_cap cn (cert _ (by have z:=D.index j.isLt;omega))
  obtain ⟨r,S,mem,kept,bin⟩:=D.prototype 1 c J positive b1 le_rfl (fun _ h=>(bd _ h).1)
    (fun j=>(smallF j).trans_lt ((le_max_right ..).trans_lt small))
    (fun j=>(bd _ (D.index j.isLt)).2.trans_lt ((le_max_left ..).trans_lt small)) range cn
  let last:=S.max' ⟨r,mem⟩
  have price(j:Fin D.J) (hj:j∈S):D.fee j≤D.fee r+1:=by linarith only [(le_abs_self (D.fee j-D.fee r)).trans (bin j hj).2.2.2.2.2.2]
  have ff(j:Fin D.J) (hj:j∈S):4*D.F r≤8*D.F j:=by linarith only [(bin j hj).2.2.1]
  obtain ⟨R,eq⟩:=grouped (A:=A) D S last (S.max'_mem _) (fun j hj=>S.le_max' j hj) _ _ price ff (fun i hi=>(nn i hi).1)
  let G:=R.group
  obtain ⟨fp,lf,pa,pb,baseCap,old⟩:=D.baseBounds r (bin r mem).1 b1 ba cn bd cert
  have uc:max b (3*D.F r)<Q^(J+1):=(max_le_max_left _ (by linarith only [lf])).trans_lt finecap
  obtain ⟨core⟩:=Ladder.lift (D.base r) baseCap q uc (by linarith only [cq,pa]) (by linarith only [pb]) (zero_lt_one.trans_le fp) (D.initial r (fun i hi=>(bd i hi).1)).1 (by simp [Division.base]) old
  have pay:=G.fees bp ba (by linarith only [fp]) cn (by rw [eq];linarith only [pa]) nn cert
  rw [eq,show D.fee r+1+4=D.fee r+5 by ring] at pay
  have count:=R.cardinal
  have coord:0<Fintype.card (Active G.outerPick):=by rw [count];exact Finset.card_pos.mpr ⟨r,mem⟩
  have lhs:(∑j:Fin D.J,D.kept 1 j:ℕ)≤(2*(⌈c⌉₊+1)*(J+2)^2)*Fintype.card (Active G.outerPick)*(core.N+1):=by
    rw [count];exact kept.trans (Nat.mul_le_mul_left _ core.length)
  have lhs':((∑j:Fin D.J,D.kept 1 j:ℕ):ℝ)≤(2*(⌈c⌉₊+1)*(J+2)^2:ℕ)*(Fintype.card (Active G.outerPick):ℝ)*(core.N+1):=by exact_mod_cast lhs
  refine ⟨⟨D.F r,D.fee r,_,fp,lf,⟨pa,pb⟩,G,D.k r,core,pay,R.size bp ba (fun i hi=>(nn i hi).1) totalU,?_,coord,?_,?_,rfl,(D.initial r (fun i h=>(bd i h).1)).2⟩⟩
  · simpa only [U,mul_assoc] using G.virtualMass (fun i hi=>(nn i hi).1) totalU
  · apply R.sharp (ref:=r) (fun j hj=>⟨(bin j hj).2.2.2.2.2.1,(bin j hj).2.2.2.2.1⟩) _ fp
    simpa only [one_mul] using (bin r mem).2.1
  · linarith only [chop,lhs']
end
end LogisticRenewal.Motif.Segments
