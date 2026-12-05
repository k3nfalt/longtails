import LongTails.Proofs.SeparableLogisticIsotonic.PeriodFunding
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Thermal LogisticRenewal.Period LogisticRenewal.Period.Pack LogisticRenewal.Period.Clock
open LongTails.Proofs LongTails.Proofs.SeparableLogisticExecution LongTails.Setups.SeparableLogisticLossGD
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q target L B P g:ℝ} {p:Params} (X:Choice a T J A b c Q)
lemma hard (h:PhysicalGuards p.n J A b c Q target L B P p.ε) (gp:0<g) (cg:g^2*target=1)
    (rp:0<p.R) (rg:p.R*g=p.γ) (eps:p.ε<Real.log 2)
    (bd:∀i<T,0≤a i ∧ a i≤A) (mass:(∑i∈Finset.range T,a i)≤c*A)
    {η:ℝ} (large:B*p.n≤η*p.R^2):
    ∃I:Instance p,∀t≤Fintype.card (Active X.G.outerPick)*(X.fine.N+1),p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  have cn:=X.paid.1.trans X.paid.2
  obtain ⟨lm,N32,P16,tp,kn,zp,bp,ba,bP,tim⟩:=h.dimensions cn
  obtain ⟨⟨C⟩,⟨F⟩⟩:=X.banks h.b1 ba bd mass h.range
  let κ:=20*Real.log P+2
  let Z:=X.table C F (Size.a L) (Size.d L) κ (physicalScale L) (scale_pos h.ll)
  have tube:Z.Controls:=X.controls C F _ _ _ _ _ h.b1 ba (Size.gains lm).2.1 kn bd mass
  obtain ⟨u,k,ub,n⟩:=X.funded C F h gp cg bd mass
  obtain ⟨I,fail⟩:=stopped Z X.rows tube u k g target B P ub rp rg (by linarith only [h.big,N32]) n eps
     (fun i=>h.precision.trans_le (ub.doses i)) large
  exact ⟨I,fun t ht=>fail t (ht.trans (X.callLower C F _ _ _ _ _))⟩
end
end LogisticRenewal.Motif.Segments.Choice
