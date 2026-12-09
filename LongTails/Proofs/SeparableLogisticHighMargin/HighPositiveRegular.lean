import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveStep
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm HighPulse LongTails.Proofs.SeparableLogisticBoxInverse
noncomputable def firstNode (B:ℝ) (f:Frame) (Z h v:ℝ):=active false B f Z h (pureQ Z v)
noncomputable def firstOut (B:ℝ) (f:Frame) (Z h v:ℝ):=realStep B f (firstNode B f Z h v)
noncomputable def nextQ (reset:Bool) (Z v:ℝ):=if reset then knob false 0 v else pureQ Z v
noncomputable def secondNode (reset:Bool) (B:ℝ) (f:Frame) (p:State) (v:ℝ):=active true B f (tilt f p) p.h (nextQ reset (tilt f p) v)
noncomputable def secondOut (reset:Bool) (B:ℝ) (f:Frame) (p:State) (v:ℝ):=
  orbit B f (secondNode reset B f p v) (if reset then 4 else 1)
lemma opening {B ν Z h v:ℝ} {f:Frame} (A:Env B ν f) (cold:exp (-(B*(f.δ/10000)))≤ν)
    (sel:v∈Icc (0:ℝ) 1) (zr:Z∈Icc (f.δ/50) (3*f.δ/10)) (hi:10*f.δ≤h):
    let p:=firstOut B f Z h v
    tilt f p∈Icc (f.δ/100) f.δ ∧ (1+18*f.δ/10)*Z≤tilt f p ∧ tilt f p≤(1+22*f.δ/10)*Z ∧
    p.h-h∈Icc 0 (f.s*ν) ∧ (v=0→f.δ/10000≤p.second f) ∧ (v=1→p.second f≤ -(f.δ/10000)) ∧
    f.δ/100≤weights B f (firstNode B f Z h v) 0:=by
  intro p;have d:=A.delta;have z':Z∈Icc (f.δ/100) f.δ:=⟨by linarith only [zr.1,d.1],by linarith only [zr.2,d.1]⟩
  have go:=unit_step A cold false sel z' hi
  have shift:=go.force;change |tilt f p-Z-f.δ*pureQ Z v|≤4*ν*f.δ at shift
  have s:19*Z/10≤pureQ Z v ∧ pureQ Z v≤21*Z/10:=(pure_band A cold z' sel).1
  have spend:4*ν≤Z/10:=by linarith only [A.small,zr.1,d.1]
  have up:tilt f p≤(1+22*f.δ/10)*Z:=by nlinarith only [(abs_le.mp shift).2,mul_le_mul_of_nonneg_left s.2 d.1.le,mul_le_mul_of_nonneg_right spend d.1.le]
  have low:(1+18*f.δ/10)*Z≤tilt f p:=by nlinarith only [(abs_le.mp shift).1,mul_le_mul_of_nonneg_left s.1 d.1.le,mul_le_mul_of_nonneg_right spend d.1.le]
  have z0:0≤Z:=by linarith only [zr.1,d.1]
  have ran:tilt f p∈Icc (f.δ/100) f.δ:=⟨by nlinarith only [low,mul_nonneg d.1.le z0,zr.1,d.1],
    by nlinarith only [up,zr.2,mul_le_mul_of_nonneg_left zr.2 d.1.le,mul_le_mul_of_nonneg_right d.2 d.1.le,d.1]⟩
  refine ⟨ran,low,up,go.height,go.left,go.right,?_⟩
  have id:weights B f (firstNode B f Z h v) 0=pureQ Z v:=go.shot;rw [id];linarith only [s.1,zr.1,d.1]
lemma regular {B ν Z h v u:ℝ} {f:Frame} (A:Env B ν f) (cold:exp (-(B*(f.δ/10000)))≤ν)
    (sel:v∈Icc (0:ℝ) 1) (sel':u∈Icc (0:ℝ) 1) (zr:Z∈Icc (f.δ/50) (3*f.δ/10)) (hi:10*f.δ≤h):
    let p:=firstOut B f Z h v;let q:=secondOut false B f p u
    (1+7*f.δ/4)*Z≤tilt f q ∧ tilt f q≤(1+9*f.δ/4)*Z ∧ q.h-h∈Icc 0 (2*f.s*ν) ∧
    (u=0→f.δ/10000≤q.first) ∧ (u=1→q.first≤ -(f.δ/10000)) ∧
    f.δ/100≤weights B f (secondNode false B f p u) 1:=by
  intro p q;obtain ⟨pg,lo,up,pr,_,_,_⟩:=opening A cold sel zr hi
  change tilt f p∈Icc _ _ at pg;change (1+18*f.δ/10)*Z≤tilt f p at lo;change tilt f p≤(1+22*f.δ/10)*Z at up
  change p.h-h∈Icc _ _ at pr
  have go:=unit_step (h:=p.h) A cold true sel' pg (by linarith only [hi,pr.1])
  have z0:|tilt f q-tilt f p-0|≤4*ν*f.δ:=go.force
  have hp:q.h-p.h∈Icc 0 (f.s*ν):=go.height
  have spend:4*ν≤Z/20:=by linarith only [A.small,zr.1,A.delta.1]
  refine ⟨by nlinarith only [lo,(abs_le.mp z0).1,mul_le_mul_of_nonneg_right spend A.delta.1.le],
    by nlinarith only [up,(abs_le.mp z0).2,mul_le_mul_of_nonneg_right spend A.delta.1.le],
    ⟨by linarith only [hp.1,pr.1],by nlinarith only [hp.2,pr.2]⟩,go.left,go.right,?_⟩
  have id:weights B f (secondNode false B f p u) 1=pureQ (tilt f p) u:=go.shot
  rw [id];linarith only [(pure_band A cold pg sel').1.1,pg.1,A.delta.1]
end LogisticUniformCollision.HighBox
