import LongTails.Proofs.SeparableLogisticIsotonic.CalendarAtom
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPair
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
noncomputable section
open CalendarLeaf CalendarTrace LogisticRenewal.Motif LogisticRenewal.Thermal
open scoped RealInnerProductSpace

attribute [local instance] Atom.ng Atom.ip Atom.fd
structure Bank (V K:ℝ) where
  I : Type
  [ft:Fintype I]
  [di:DecidableEq I]
  E : Type
  [ng:NormedAddCommGroup E]
  [ip:InnerProductSpace ℝ E]
  [fd:FiniteDimensional ℝ E]
  trace : CalendarTrace.Trace I E
  valid : Shape trace V (V^4) (K^100) (1/8) 1

attribute [local instance] Bank.ng Bank.ip Bank.fd Bank.ft Bank.di

lemma four {V K r c a b d:ℝ} {J:ℕ} (k64:64≤K) (r64:64≤r) (rk:r≤K) (v1:1≤V)
    (A:Atom V c K r J) (B:Atom V a K r J) (D:Atom V b K r J) (F:Atom V d K r J):
    ∃X:Bank V K, envelope V c*envelope V a*envelope V b*envelope V d≤X.trace.length ∧
      ‖X.trace.axis‖^2=‖A.trace.axis‖^2+‖B.trace.axis‖^2+‖D.trace.axis‖^2+‖F.trace.axis‖^2:=by
  classical
  have r1:1≤r:=by linarith only [r64]
  have rp:=zero_lt_one.trans_le r1
  have u:1-4/r≤1:=sub_le_self _ (div_nonneg (by norm_num) rp.le)
  obtain ⟨P,p,plen,pc⟩:=pair A.trace B.trace A.valid B.valid k64 r1 rk v1 le_rfl (by norm_num) u
  obtain ⟨Q,q,qlen,qc⟩:=pair D.trace F.trace D.valid F.valid k64 r1 rk v1 le_rfl (by norm_num) u
  have kk:K≤K^10:=by simpa only [pow_one] using CalendarPayment.power (i:=1) (j:=10) k64 (by decide)
  have w:V≤V^2:=by simpa only [pow_one] using pow_le_pow_right₀ v1 (by decide:1≤2)
  have u':1-4/r+1/r≤1:=by nlinarith only [one_div_pos.mpr rp,show 4/r=4*(1/r) by ring]
  obtain ⟨T,t,tlen,tc⟩:=pair P Q p q (k64.trans kk) r1 (rk.trans kk) v1 w (by norm_num) u'
  have uu:1-4/r+1/r+1/r≤1:=by nlinarith only [one_div_pos.mpr rp,show 4/r=4*(1/r) by ring]
  rw [←pow_mul,←pow_mul] at t
  change Shape T V (V^4) (K^100) ((1/2/2:ℝ)/2) (1-4/r+1/r+1/r) at t
  have h:Shape T V (V^4) (K^100) (1/8) 1:={t with norm:=fun i=> ⟨by linarith only [(t.norm i).1],(t.norm i).2.trans uu⟩}
  refine ⟨⟨_,_,T,h⟩,?_,?_⟩
  · change _≤T.length
    rw [tlen,plen,qlen]
    have p':envelope V c*envelope V a≤(A.trace.length+1)*B.trace.length:=Nat.mul_le_mul (A.len.trans (by omega)) B.len
    have q':envelope V b*envelope V d≤(D.trace.length+1)*F.trace.length:=Nat.mul_le_mul (D.len.trans (by omega)) F.len
    rw [Nat.mul_assoc (envelope V c*envelope V a)]
    exact Nat.mul_le_mul (p'.trans (by omega)) q'
  · change ‖T.axis‖^2=_
    rw [tc,pc,qc];ring

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
