import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxLevel
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxAngle
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmClimb
import LongTails.Proofs.SeparableLogisticRelay.AdjustableLanding
import LongTails.Proofs.SeparableLogisticRelay.AdjustableReplay
import LongTails.Proofs.SeparableLogisticRelay.AdjustableSplice
import LongTails.Proofs.SeparableLogisticRelay.AdjustableBurn
import LongTails.Proofs.SeparableLogisticRelay.AdjustableCosts
import LongTails.Proofs.SeparableLogisticRelay.AdjustableWord
import LongTails.Proofs.SeparableLogisticRelay.AdjustableTune
import LongTails.Proofs.SeparableLogisticRelay.CollisionSaturated
import LongTails.Proofs.SeparableLogisticPlanarShooting
import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
import LongTails.Proofs.SeparableLogisticRelay.AdjustableGuard
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable HighWarm Param LongTails.Proofs.SeparableLogisticMixedRows
noncomputable def burnEnd (f:Frame) (B:ℝ) (J:ℕ):State:=orbit B f (State.start f) (11*J+6)
noncomputable def seed (f:Frame) (B t:ℝ) (J m:ℕ):State:=orbit B f (realStep B f (tapped B t f (burnEnd f B J))) m
lemma landed {f:Frame} {J m:ℕ} {t B E U:ℝ} (hp:100≤U) (bp:1000≤B) (maxB:B≤U^3)
    (steps:((11*J+6:ℕ):ℝ)≤U^2) (dur:(m:ℝ)≤U^2)
    (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10)) (dp:0<f.δ) (du:f.δ≤1/10^6) (sp:0≤f.s)
    (heat:1000*log U≤B*f.δ) (hot:1000≤B*f.δ)
    (selected:t-1/6∈Icc f.δ (3*f.δ/2)) (er:E∈Icc (-(95/100):ℝ) (-(93/100)))
    (match':(m:ℝ)+1+(1-f.k)*total J-f.k/6=E) (tap0:|total J*drift f-f.b/8|≤f.δ)
    (G:∀i j,|gram (lift f) i j|≤1):
    let p:=burnEnd f B J;let w:=seed f B t J m
    |p.third f-(total J*drift f-f.b/8)|≤1/(1000*B) ∧
    |tilt f w-f.δ*E|≤f.δ/1000 ∧ |w.h-f.s*(total J+t)|≤15/(1000*B) ∧
    (t-1/6=f.δ → w.second f≤ -(f.δ/10)) ∧ (t-1/6=3*f.δ/2 → f.δ/10≤w.second f):=by
  intro p w
  let M:=total J;let n:=11*J+6;let e:=3*(n:ℝ)*exp (-(B*(f.δ/4)))
  have mp:0≤M:=by dsimp only [M,total];positivity
  have b0:0<B:=by linarith only [bp]
  have d0:f.δ≤1/1000:=by linarith only [du]
  have tp:t∈Icc (1/8:ℝ) (1/4):=⟨by linarith only [selected.1,dp],by linarith only [selected.2,du]⟩
  have tgt:|t-1/6|≤3*f.δ/2:=by rw [abs_of_nonneg (dp.le.trans selected.1)];exact selected.2
  obtain ⟨old,fit,pay,tiny⟩:=costs hp bp heat maxB steps dur
  have near:same f e p (mix M f.k f.s f.δ):=by
    intro i;have h:=burn b0.le J θ kr dp d0 sp tap0 G old n le_rfl i
    change |margin p f i-margin (tape f (11*J+6)) f i|≤e at h;rw [anchor] at h
    have eq:location f M (1/8)=mix M f.k f.s f.δ:=by dsimp only [location,mix];congr 1; ring
    rwa [show total J=M by rfl,eq] at h
  have ep:0≤e:=by dsimp only [e];positivity
  have bound:e≤penalty B f.δ e:=by
    have C:=exp_pos (-(B*(f.δ/8)))
    dsimp only [penalty]
    nlinarith only [ep,C,mul_nonneg b0.le ep,mul_nonneg (sq_nonneg B) ep,mul_nonneg b0.le C.le]
  have cr:e≤1/(1000*B):=by
    change penalty B f.δ e+3*(m:ℝ)*exp (-(B*(f.δ/8)))≤_ at tiny
    nlinarith only [bound,tiny,mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (exp_pos (-(B*(f.δ/8)))).le]
  have loc:=near 2
  change |p.third f-(mix M f.k f.s f.δ).third f|≤e at loc
  have eq:(mix M f.k f.s f.δ).third f=M*drift f-f.b/8:=by dsimp only [mix,State.third,drift];ring
  rw [eq] at loc
  have land:=force_landing m p θ kr dp d0 sp mp bp hot tp tgt (by linarith only [er.2]) match' tap0 ep G near fit pay m le_rfl
  refine ⟨loc.trans cr,?_⟩
  apply initial_level kr θ ⟨dp,du⟩ sp mp hot selected er match'
  exact fun i=>(land i).trans tiny
end LogisticUniformCollision.HighBox
