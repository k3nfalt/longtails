import LongTails.Proofs.SeparableLogisticIsotonic.PeriodLift
namespace LogisticRenewal.Period.Pack
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period.Clock
open LongTails.Proofs LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
lemma stopped (hm:0<m) (ctrl:A.Controls) (u:Spatial E F n m) (k:ℕ) (g c B P:ℝ) (bound:Bounds A u k g c B P)
    {p:Params} {η:ℝ} (rp:0<p.R) (gR:p.R*g=p.γ) (cap:B*p.n≤P)
    (size:1+(k+∑i,samples A B i)=(p.n:ℕ)) (he:p.ε<Real.log 2)
    (eps:∀i,p.ε*(B*p.n)<A.dose i) (large:B*p.n≤η*p.R^2):
    ∃I:Instance p,∀t≤ends n A.select m,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  classical
  let S:=schedule A hm ctrl.fp (fun j=>bound.doses (.inr j))
  obtain ⟨Q,v,qg,qB,qP,qk,mult,od,odlim,war⟩:=pack A hm ctrl u k g c B P bound
  have bp:0<B:=zero_lt_one.trans_le bound.bp
  have hp:0<B*(p.n:ℝ):=by positivity
  let l:=η*p.R^2/(B*(p.n:ℝ))
  have hl:1≤l:=(one_le_div hp).mpr large
  have lp:0<l:=zero_lt_one.trans_le hl
  let V:=SeparableLogisticPeriodicScale.bank Q v od odlim war hl
  have fact:l*(B*p.n)=η*p.R^2:=div_mul_cancel₀ _ hp.ne'
  apply SeparableLogisticPeriodicHard.hard V (h:=l*(B*p.n)) rp (by change p.R*Q.g=p.γ;rw [qg];exact gR) fact
  · change l*Q.B*(p.n:ℝ)=_;rw [qB,mul_assoc]
  · change l*(B*(p.n:ℝ))≤l*Q.P;rw [qP];exact mul_le_mul_of_nonneg_left cap lp.le
  · intro i;let j:=reprRow.symm i
    have eq:reprRow j=i:=Equiv.apply_symm_apply _ _
    change 0<Q.m i;rw [←eq,mult]
    apply Nat.ceil_pos.mpr;exact div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (bound.doses j))) bp
  · change 1+(Q.k+∑i,Q.m i)=_;rw [qk,←reprRow.sum_comp Q.m];simp_rw [mult];exact size
  · intro t;change p.ε*(l*(B*(p.n:ℝ)))<l*A.dose (row A.select t)
    exact (show p.ε*(l*(B*(p.n:ℝ)))=l*(p.ε*(B*p.n)) by ring).trans_lt (mul_lt_mul_of_pos_left (eps _) lp)
  · exact he
end
end LogisticRenewal.Period.Pack
