import LongTails.Proofs.SeparableLogisticRelay.AdjustableLanding
import LongTails.Proofs.SeparableLogisticRelay.AdjustableClimb
import LongTails.Proofs.SeparableLogisticRelay.AdjustableReplay
import LongTails.Proofs.SeparableLogisticRelay.AdjustableSplice
namespace LogisticUniformCollision.Adjustable
open Replay Real Set LongTails.Proofs.SeparableLogisticMixedRows
lemma heated_junction {f:Frame} {M t e B E:ℝ} (m:ℕ) (p:State) (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10))
    (dp:0<f.δ) (du:f.δ≤1/1000) (sp:0≤f.s) (mp:0≤M) (bp:1000≤B) (_heat:1000≤B*f.δ)
    (tp:t∈Icc (1/8:ℝ) (1/4)) (_sel:|t-1/6|≤3*f.δ/2) (_modulus:e≤ -(9/10))
    (_match':(m:ℝ)+1+(1-f.k)*M-f.k/6=e) (tap0:|M*drift f-f.b/8|≤f.δ)
    (exact':t=sigmoid (-(B*(M*drift f-f.b/8)))) (ep:0≤E)
    (G:∀i j,|gram (Param.lift f) i j|≤1) (near:same f E p (mix M f.k f.s f.δ))
    (fit:penalty B f.δ E≤f.δ/8) (_price:3*(m:ℝ)*exp (-(B*(f.δ/8)))≤f.δ/8):
    p.second f≤0 ∧ (realStep B f p).first≤0:=by
  let w:=mix M f.k f.s f.δ;let q:=w.add f 0 1 t;let j:=q.add f 1 0 0
  let z:=![0,1,t];let u:Fin 3→ℝ:=![1,0,0]
  have positive:0<B:=by linarith only [bp]
  have sig:=junction θ kr dp.le du mp sp tp tap0
  obtain ⟨first,second,third,s1,s2,s3⟩:=sig
  change _≤w.first at first;change w.second f≤_ at second
  let cost:=exp (-(B*(f.δ/8)))
  let E1:=(1+3*B)*E+3*cost
  have signs (i:Fin 3):z i=sigmoid (-(B*margin w f i)) ∨ (z i=0 ∧ f.δ/8≤margin w f i) ∨ (z i=1 ∧ margin w f i≤ -(f.δ/8)):=by
    fin_cases i
    · exact Or.inr (Or.inl ⟨rfl,by change _≤w.first;linarith only [first,du]⟩)
    · exact Or.inr (Or.inr ⟨rfl,by change w.second f≤_;linarith only [second,du]⟩)
    · exact Or.inl (by change t=sigmoid (-(B*w.third f));rw [third];exact exact')
  have one':same f E1 (realStep B f p) q:=one positive.le ep G near z signs
  have exp0:0≤cost:=(exp_pos _).le
  have rel:E≤E1:=by dsimp only [E1];nlinarith only [mul_nonneg positive.le ep,exp0]
  have fit':E1≤f.δ/8:=by
    have es:0≤E1:=ep.trans rel
    change (1+3*B)*E1+3*cost≤f.δ/8 at fit
    nlinarith only [fit,mul_nonneg positive.le es,exp0]
  have prev:=near 1
  have post:=one' 0
  change |p.second f-w.second f|≤E at prev
  change |(realStep B f p).first-q.first|≤E1 at post
  change q.first≤_ at s1
  exact ⟨by linarith only [(abs_le.mp prev).2,second,rel,fit',du],by linarith only [(abs_le.mp post).2,s1,fit',du]⟩
end LogisticUniformCollision.Adjustable
