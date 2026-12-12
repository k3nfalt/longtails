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
  have ha : f.a ∈ Icc (999/1000:ℝ) 1 := by dsimp [Frame.a]; constructor <;> linarith only [d.1,d.2]
  have ranges := HighPulse.companion_scores f w (s:=f.δ/10000) (low:=198*Z/100) (high:=202*Z/100)
    s zp (by norm_num) ha (by linarith only [zp]) (by linarith only [zp])
    (by linarith only [z.1,zp]) (by linarith only [z.1,zp])
  have main : read (!a) f w ∈ Icc (198*Z/100) (202*Z/100) := by
    cases a
    · exact ranges.1 small
    · exact ranges.2 small
  have selected : read a f w ≤ 5*f.δ/2 := by linarith only [(abs_le.mp small).2,d.1]
  have other : read (!a) f w ≤ 5*f.δ/2 := by linarith only [main.2,z.2,d.1]
  have caps : w.first ≤ 5*f.δ/2 ∧ w.second f ≤ 5*f.δ/2 := by
    cases a
    · exact ⟨selected,other⟩
    · exact ⟨other,selected⟩
  have lower := third_from_caps f w (by linarith only [A.theta,A.band.1]) (by linarith only [A.band.1])
    caps.1 caps.2
  rw [A.theta] at lower
  exact ⟨main, by nlinarith only [lower,high,mul_le_mul_of_nonneg_right A.band.2 d.1.le,d.1]⟩

end LogisticUniformCollision.HighBox
