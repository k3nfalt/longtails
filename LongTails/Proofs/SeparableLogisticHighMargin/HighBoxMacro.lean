import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPin
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmIgnite
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm AdjustableReset LongTails.Proofs.SeparableLogisticBoxInverse
noncomputable def knob (hot:Bool) (d v:ℝ):=if hot then 1-d*(3/2-v) else 18/100+(14/100)*v
noncomputable def timed (hot:Bool):ℕ:=if hot then 1 else 3
noncomputable def evolve (hot:Bool) (B:ℝ) (f:Frame) (Z h v:ℝ):State:=
  orbit B f (entry B f Z h (knob hot f.δ v)) (timed hot)
structure Env (B ν:ℝ) (f:Frame):Prop where
  coeff:Coeff f
  band:f.k∈Icc (5/4:ℝ) (13/10)
  theta:f.θ=3/4
  delta:f.δ∈Ioc (0:ℝ) (1/10^6)
  leak:f.s∈Icc (0:ℝ) f.δ
  positive:0<B
  ghost:exp (-(B*(f.δ/1000)))≤ν
  small:ν≤f.δ/100000
lemma bounds {B ν:ℝ} {f:Frame} (A:Env B ν f) (hot:Bool) {v:ℝ} (mem:v∈Icc (0:ℝ) 1):
    let q:=knob hot f.δ v
    q∈Ioo (0:ℝ) 1 ∧ |odds q/B|≤f.δ/1000 ∧
      (hot=false → q∈Icc (18/100:ℝ) (32/100)) ∧ (hot=true → q=1-f.δ*(3/2-v)):=by
  intro q;have d:=A.delta
  have cover:q∈Icc (f.δ/4) (1-f.δ/4):=by
    cases hot
    · change  _≤18/100+14/100*v ∧ 18/100+14/100*v≤_
      constructor <;> linarith only [d.1,d.2,mem.1,mem.2]
    · change _≤1-f.δ*(3/2-v) ∧ 1-f.δ*(3/2-v)≤_
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left mem.1 d.1.le,mul_le_mul_of_nonneg_left mem.2 d.1.le,d.1,d.2]
  refine ⟨⟨by linarith only [cover.1,d.1],by linarith only [cover.2,d.1]⟩,odds_width A.positive (by linarith only [d.1]) cover (lt_of_le_of_lt A.ghost (by linarith only [A.small,d.1])),?_,?_⟩
  · intro eq;subst hot;change _≤18/100+14/100*v ∧ 18/100+14/100*v≤_;constructor <;> linarith only [mem.1,mem.2]
  · intro eq;subst hot;rfl
structure Report (hot:Bool) (B ν:ℝ) (f:Frame) (Z h v:ℝ):Prop where
  slow:|tilt f (evolve hot B f Z h v)-Z-(if hot then f.δ else -((f.k-5/4)*f.δ))|≤12*ν*f.δ
  height:(evolve hot B f Z h v).h-h∈Icc (if hot then 0 else f.s/2) (3*f.s)
  left:v=0→(evolve hot B f Z h v).second f≤ -(f.δ/10)
  right:v=1→f.δ/10≤(evolve hot B f Z h v).second f
  active:∀j<timed hot,∃i,1/2≤weights B f (orbit B f (entry B f Z h (knob hot f.δ v)) j) i
lemma cycle {B ν:ℝ} {f:Frame} (A:Env B ν f) (hot:Bool) {Z h v:ℝ} (mem:v∈Icc (0:ℝ) 1)
    (val:Z∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ)) (height:h∈Icc (0:ℝ) (3/10)):
    Report hot B ν f Z h v:=by
  let q:=knob hot f.δ v;let z:=odds q/B;let p:=entry B f Z h q
  obtain ⟨q0,qr,burstLevel,heatLevel⟩:=bounds A hot mem
  have eq:weights B f p 1=q:=engagement f Z h A.positive q0
  have nz:0≤ν:=(exp_pos _).le.trans A.ghost
  have cold:exp (-(B*(f.δ/4)))≤ν:=(exp_le_exp.mpr (by nlinarith only [mul_nonneg A.positive.le A.delta.1.le])).trans A.ghost
  have x:=coordinates f Z h z
  have arc:=dark A.band A.theta ⟨A.delta.1.le,A.delta.2⟩ A.positive.le cold val (qr.trans (by linarith only [A.delta.1])) height.1
  change 1-ν≤weights B f p 0 ∧ weights B f p 2≤ν ∧ |p.lam|≤3*f.δ ∧ |p.E|≤3*f.δ at arc
  have point:p.second f=z:=x.1;have til:tilt f p=Z:=x.2.1;have hi:p.h=h:=rfl
  have smallν:ν≤1/10000:=by linarith only [A.small,A.delta.2]
  have visible:1/2≤weights B f p 0:=by linarith only [arc.1,smallν]
  cases hot
  · have no:exp (-B/1000)≤ν:=(exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left A.delta.2 A.positive.le,A.positive])).trans A.ghost
    have r:=HighBox.burst A.coeff A.band A.theta ⟨A.delta.1.le,by linarith only [A.delta.2]⟩ A.leak A.positive.le no smallν
      (show p.E∈Icc (-(1/1000):ℝ) (1/1000) from ⟨by linarith only [(abs_le.mp arc.2.2.2).1,A.delta.2],by linarith only [(abs_le.mp arc.2.2.2).2,A.delta.2]⟩)
      height (show p.lam∈Icc (-(1/1000):ℝ) (1/1000) from ⟨by linarith only [(abs_le.mp arc.2.2.1).1,A.delta.2],by linarith only [(abs_le.mp arc.2.2.1).2,A.delta.2]⟩)
      arc.1 (eq ▸ burstLevel rfl) arc.2.1
    let out:=orbit B f p 3
    have step:|tilt f out-Z+(f.k-5/4)*f.δ|≤12*ν*f.δ:=by rw [←til];exact r.slow
    have outsmall:|tilt f out|≤4*f.δ:=by
      rw [abs_le];constructor <;> nlinarith only [(abs_le.mp step).1,(abs_le.mp step).2,val.1,val.2,mul_le_mul_of_nonneg_right A.band.1 A.delta.1.le,
        mul_le_mul_of_nonneg_right A.band.2 A.delta.1.le,mul_le_mul_of_nonneg_right smallν A.delta.1.le,mul_nonneg nz A.delta.1.le,A.delta.1]
    have drift:=r.axis;change |out.lam-(p.lam+1/4-weights B f p 1)|≤8*ν at drift;rw [eq] at drift
    have ax:=axis f out
    refine ⟨by change |tilt f out-Z- -((f.k-5/4)*f.δ)|≤_;simpa [sub_neg_eq_add] using step,?_,?_,?_,?_⟩
    · change f.s/2≤out.h-h ∧ out.h-h≤_;constructor <;> nlinarith only [r.height.1,r.height.2,hi,mul_le_mul_of_nonneg_right smallν A.leak.1,mul_nonneg nz A.leak.1,A.leak.1]
    · intro edge;change out.second f≤_;have eqq:q=18/100:=by change 18/100+14/100*v=_;rw [edge];ring
      linarith only [ax,(abs_le.mp drift).1,(abs_le.mp outsmall).2,(abs_le.mp arc.2.2.1).1,eqq,smallν,A.delta.2]
    · intro edge;change _≤out.second f;have eqq:q=32/100:=by change 18/100+14/100*v=_;rw [edge];ring
      linarith only [ax,(abs_le.mp drift).2,(abs_le.mp outsmall).1,(abs_le.mp arc.2.2.1).2,eqq,smallν,A.delta.2]
    · intro j lt;change j<3 at lt;interval_cases j
      · exact ⟨0,visible⟩
      · exact ⟨1,by linarith only [r.first.2.1,smallν]⟩
      · exact ⟨0,by linarith only [r.second.1,smallν]⟩
  · let out:=realStep B f p
    obtain ⟨slow,high⟩:=HighBox.heat A.band A.theta A.delta.1.le A.leak.1 arc.1 arc.2.1
    have fact:=factors A.band A.theta ⟨A.delta.1.le,A.delta.2⟩
    have angle: f.a∈Icc (0:ℝ) 1:=⟨by linarith only [fact.1.1],fact.1.2⟩
    have read:=heat_score angle (by simpa only [Frame.d,mul_comm f.δ f.k] using fact.2.2.2) arc.1 arc.2.1
    rw [point,eq] at read
    have aq:q=1-f.δ*(3/2-v):=heatLevel rfl
    change |out.second f-(z-f.a+q)|≤2*ν at read
    have aus:f.a=1-f.δ:=rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · change |tilt f out-Z-f.δ|≤_;rw [←til];nlinarith only [slow,mul_nonneg nz A.delta.1.le]
    · change 0≤out.h-h ∧ out.h-h≤_;constructor <;> nlinarith only [high.1,high.2,hi,mul_le_mul_of_nonneg_right smallν A.leak.1,A.leak.1]
    · intro edge;change out.second f≤_;rw [edge] at aq;nlinarith only [(abs_le.mp read).2,(abs_le.mp qr).2,aus,aq,A.small,A.delta.1]
    · intro edge;change _≤out.second f;rw [edge] at aq;nlinarith only [(abs_le.mp read).1,(abs_le.mp qr).1,aus,aq,A.small,A.delta.1]
    · intro j lt;change j<1 at lt;have eqj:j=0:=by omega
      subst j;exact ⟨0,visible⟩
end LogisticUniformCollision.HighBox
