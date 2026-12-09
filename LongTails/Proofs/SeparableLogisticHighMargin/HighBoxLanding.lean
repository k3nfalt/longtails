import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxTap
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmClimb
import LongTails.Proofs.SeparableLogisticRelay.AdjustableLanding
import LongTails.Proofs.SeparableLogisticRelay.AdjustableReplay
import LongTails.Proofs.SeparableLogisticRelay.AdjustableSplice
namespace LogisticUniformCollision.HighBox
open Adjustable Replay Real Set LongTails.Proofs.SeparableLogisticMixedRows
lemma force_landing {f:Frame} {M t e B E:ℝ} (m:ℕ) (p:State) (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10))
    (dp:0<f.δ) (du:f.δ≤1/1000) (sp:0≤f.s) (mp:0≤M) (bp:1000≤B) (heat:1000≤B*f.δ)
    (tp:t∈Icc (1/8:ℝ) (1/4)) (sel:|t-1/6|≤3*f.δ/2) (modulus:e≤ -(9/10))
    (match':(m:ℝ)+1+(1-f.k)*M-f.k/6=e) (tap0:|M*drift f-f.b/8|≤f.δ)
    (ep:0≤E)
    (G:∀i j,|gram (Param.lift f) i j|≤1) (near:same f E p (mix M f.k f.s f.δ))
    (fit:penalty B f.δ E≤f.δ/8) (price:3*(m:ℝ)*exp (-(B*(f.δ/8)))≤f.δ/8):
    let p':=realStep B f (tapped B t f p)
    ∀j≤m, same f (penalty B f.δ E+3*(j:ℝ)*exp (-(B*(f.δ/8)))) (orbit B f p' j)
      (attained M f.k f.s f.δ t j):=by
  intro p'
  let w:=mix M f.k f.s f.δ;let q:=w.add f 0 1 t;let j:=q.add f 1 0 0
  let z:=![0,1,t];let u:Fin 3→ℝ:=![1,0,0]
  have positive:0<B:=by linarith only [bp]
  have sig:=junction θ kr dp.le du mp sp tp tap0
  obtain ⟨first,second,third,s1,s2,s3⟩:=sig
  change _≤w.first at first;change w.second f≤_ at second
  let cost:=exp (-(B*(f.δ/8)))
  let E1:=(1+3*B)*E+3*cost
  have τ:cost≤f.δ/8:=by
    have epay:0≤E1:=by dsimp only [E1,cost];positivity
    change (1+3*B)*E1+3*cost≤_ at fit
    nlinarith only [fit,epay,mul_nonneg positive.le epay,exp_pos (-(B*(f.δ/8)))]
  have cash:E≤f.δ/8:=by
    have s1:0≤E1:=by dsimp only [E1,cost];positivity
    change (1+3*B)*E1+3*cost≤_ at fit
    have s2:E≤E1:=by dsimp only [E1,cost];nlinarith only [mul_nonneg positive.le ep,exp_pos (-(B*(f.δ/8)))]
    nlinarith only [s2,mul_nonneg positive.le s1,fit,exp_pos (-(B*(f.δ/8)))]
  have fee:exp (-(B/1000))≤cost:=exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left du positive.le,bp])
  have guard':=tap_guard p θ kr dp du sp mp positive.le tp tap0 ep near (by linarith only [cash,du]) G fee
  have one':same f E1 (tapped B t f p) q:=by
    intro i;apply (guard'.1 i).trans;dsimp only [E1,cost]
    nlinarith only [mul_nonneg positive.le ep,exp_pos (-(B*(f.δ/8)))]
  have e0:0≤E1:=by dsimp only [E1,cost];positivity
  have signs' (i:Fin 3):u i=sigmoid (-(B*margin q f i)) ∨ (u i=0 ∧ f.δ/8≤margin q f i) ∨ (u i=1 ∧ margin q f i≤ -(f.δ/8)):=by
    fin_cases i
    · exact Or.inr (Or.inr ⟨rfl,by change q.first≤_;change q.first≤_ at s1;linarith only [s1,du]⟩)
    · exact Or.inr (Or.inl ⟨rfl,by change _≤q.second f;change _≤q.second f at s2;linarith only [s2,du]⟩)
    · exact Or.inr (Or.inl ⟨rfl,by change _≤q.third f;change _≤q.third f at s3;linarith only [s3,du]⟩)
  have landing':same f (penalty B f.δ E) p' j:=one positive.le e0 G one' u signs'
  let Q (i:ℕ):=attained M f.k f.s f.δ t i
  have zero:Q 0=j:= (through f θ M t 0).symm
  have adv (i):Q (i+1)=(Q i).add f 1 1 0:=by unfold Q;dsimp only [attained,State.add];congr 1 <;> push_cast <;> ring
  apply many positive.le (by positivity) fit m G landing' (fun _=>![1,1,0]) Q zero (fun i _=>adv i) _ price
  intro i bound k
  obtain ⟨a,b,c⟩:=negative_climb bound θ dp du kr sp mp bp heat sel modulus match'
  fin_cases k
  · right;exact ⟨rfl,by change (Q i).first≤_;change (Q i).first≤_ at a;linarith only [a,dp]⟩
  · right;exact ⟨rfl,by change (Q i).second f≤_;change (Q i).second f≤_ at b;linarith only [b,dp]⟩
  · left;exact ⟨rfl,by change _≤(Q i).third f;change _≤(Q i).third f at c;linarith only [c,dp]⟩
end LogisticUniformCollision.HighBox
