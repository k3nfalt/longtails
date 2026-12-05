import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxMacro
import LongTails.Proofs.SeparableLogisticHighMargin.HighPairStep
namespace LogisticUniformCollision.HighBox
open Replay HighWarm HighPulse Real Set LongTails.Proofs.SeparableLogisticBoxInverse
noncomputable def pureQ (Z v:ℝ):=(19/10+v/5)*Z
noncomputable def firstChart (f:Frame) (Z h ξ:ℝ):State:=
  let ell:=(ξ-Z)/f.a;⟨ell,Z-f.δ*ell,h⟩
noncomputable def chart (second:Bool) (f:Frame) (Z h ξ:ℝ):State:=
  if second then clampSecond f Z h ξ else firstChart f Z h ξ
lemma chart_coords {f:Frame} (az:f.a≠0) (a:Bool) (Z h ξ:ℝ):
    let w:=chart a f Z h ξ;read a f w=ξ ∧ tilt f w=Z ∧ w.h=h:=by
  intro w;cases a
  · change (ξ-Z)/f.a+(Z-f.δ*((ξ-Z)/f.a))=ξ ∧ Z-f.δ*((ξ-Z)/f.a)+f.δ*((ξ-Z)/f.a)=Z ∧ h=h
    constructor
    · field_simp;dsimp only [Frame.a];ring
    · exact ⟨by ring,rfl⟩
  · exact coordinates ..
lemma chart_back {f:Frame} (az:f.a≠0) (a:Bool) (w:State):chart a f (tilt f w) w.h (read a f w)=w:=by
  cases a
  · cases w with
    | mk l e h=>
      change firstChart f (e+f.δ*l) h (l+e)=_
      have eq:(l+e-(e+f.δ*l))/f.a=l:=by field_simp;dsimp only [Frame.a];ring
      dsimp only [firstChart];rw [eq];congr 1; ring
  · exact recover ..
lemma pure_band {B ν Z v:ℝ} {f:Frame} (A:Env B ν f) (tight:exp (-(B*(f.δ/10000)))≤ν)
    (z:Z∈Icc (f.δ/100) f.δ) (control:v∈Icc (0:ℝ) 1):
    let q:=pureQ Z v
    q∈Icc (19*Z/10) (21*Z/10) ∧ q∈Ioo (0:ℝ) 1 ∧ |odds q/B|≤f.δ/10000:=by
  intro q;have zp:0<Z:=by linarith only [z.1,A.delta.1]
  have pl:q∈Icc (19*Z/10) (21*Z/10):=by dsimp only [q,pureQ];constructor <;> nlinarith only [mul_le_mul_of_nonneg_right control.1 zp.le,mul_le_mul_of_nonneg_right control.2 zp.le]
  have ok:q∈Icc (f.δ/100) (1-f.δ/100):=⟨by linarith only [pl.1,z.1,zp],by linarith only [pl.2,z.2,A.delta.2]⟩
  exact ⟨pl,⟨by linarith only [ok.1,A.delta.1],by linarith only [ok.2,A.delta.1]⟩,
    odds_width A.positive (by linarith only [A.delta.1]) ok (tight.trans_lt (by linarith only [A.small,A.delta.1]))⟩
lemma pair_sides {B ν Z:ℝ} {f:Frame} {w:State} (A:Env B ν f) (a:Bool) (s:tilt f w=Z)
    (z:Z∈Icc (f.δ/100) f.δ) (small:|read a f w|≤f.δ/10000) (high:10*f.δ≤w.h):
    read (!a) f w∈Icc (198*Z/100) (202*Z/100) ∧ f.δ≤w.third f:=by
  have d:=A.delta;have zp:0≤Z:=by linarith only [z.1,d.1]
  obtain ⟨ar,br,kr,_⟩:=factors A.band A.theta ⟨d.1.le,d.2⟩
  have a0:0≤f.a:=by linarith only [ar.1]
  have a1:999/1000≤f.a:=by change 999/1000≤1-f.δ;linarith only [d.2]
  have eq:=HighPulse.pair_tilt f w;rw [s] at eq
  have u: (1+f.a)*Z∈Icc (1999*Z/1000) (2*Z):=by constructor <;> nlinarith only [mul_le_mul_of_nonneg_right ar.2 zp,mul_le_mul_of_nonneg_right a1 zp]
  have zlo:f.δ/100≤Z:=z.1
  have zhi:Z≤f.δ:=z.2
  have δpos:0<f.δ:=A.delta.1
  have main:read (!a) f w∈Icc (198*Z/100) (202*Z/100):=by
    cases a
    · change |w.first|≤_ at small;change _≤w.second f ∧ w.second f≤_
      constructor <;> by_contra! nn
      · nlinarith only [eq,u.1,(abs_le.mp small).2,mul_le_mul_of_nonneg_left nn.le a0,mul_le_mul_of_nonneg_right ar.2 zp,zlo,zp,nn,δpos]
      · nlinarith only [eq,u.2,(abs_le.mp small).1,mul_le_mul_of_nonneg_left nn.le a0,mul_le_mul_of_nonneg_right a1 zp,zlo,zp,nn,δpos]
    · change |w.second f|≤_ at small;change _≤w.first ∧ w.first≤_
      constructor <;> nlinarith only [eq,u.1,u.2,mul_le_mul_of_nonneg_left (abs_le.mp small).1 a0,mul_le_mul_of_nonneg_left (abs_le.mp small).2 a0,mul_le_mul_of_nonneg_right ar.2 d.1.le,z.1,zp]
  have sv:w.second f∈Icc (-(f.δ/10000)) (3*f.δ):=by
    cases a
    · change w.second f∈Icc _ _ at main
      exact ⟨by linarith only [main.1,zp,d.1],by linarith only [main.2,zhi,δpos]⟩
    · exact ⟨(abs_le.mp small).1,by change |w.second f|≤_ at small;linarith only [(abs_le.mp small).2,d.1]⟩
  have ell:=axis f w;rw [s] at ell
  have E:=vertical f w;rw [s] at E
  have lu:w.lam≤2*f.δ:=by linarith only [ell,z.2,sv.1,d.1]
  have eu:w.E≤15*f.δ/10:=by nlinarith only [E,sv.2,mul_le_mul_of_nonneg_left sv.2 d.1.le,mul_le_mul_of_nonneg_right d.2 d.1.le,mul_le_mul_of_nonneg_right ar.2 zp,z.2,d.1]
  have ba:0≤f.b:=by linarith only [br.1]
  have ka:0≤f.K:=by linarith only [kr.1]
  refine ⟨main,?_⟩;change f.δ≤w.h-f.b*w.lam-f.K*w.E
  nlinarith only [high,mul_le_mul_of_nonneg_left lu ba,mul_le_mul_of_nonneg_left eu ka,mul_le_mul_of_nonneg_right br.2 d.1.le,mul_le_mul_of_nonneg_right kr.2 d.1.le,d.1]
end LogisticUniformCollision.HighBox
