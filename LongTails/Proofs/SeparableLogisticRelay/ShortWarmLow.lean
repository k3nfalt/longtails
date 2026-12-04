import LongTails.Proofs.SeparableLogisticRelay.RelayWarmPhysical

namespace LogisticUniformCollision.ShortSeed

open Replay Warm Real Set

structure LowGeometry (f:Frame) : Prop where
  axial : f.a∈Icc (99999/100000:ℝ) 1
  coupling : f.d∈Icc (74999/100000:ℝ) (75001/100000)
  cross : f.b∈Icc (74999/100000:ℝ) (75001/100000)
  norm : f.z∈Icc (0:ℝ) 1
  pitch : f.k=4
  tilt : f.K+f.b/f.a∈Icc (94999/10000:ℝ) (95001/10000)
  scale : f.s∈Icc 0 (f.δ/10000)

lemma low_step {B η:ℝ} {f:Frame} {w:State} (b:10^8≤B) (tiny:η≤1/1000000)
    (noise:exp (-B/1000)≤1/1000000) (G:LowGeometry f)
    (h:Near B f w η) (raw:|w.X f B|≤8) (wp:W w f≤19/100)
    (t:r B f w 0 1∈Icc (14/100:ℝ) (37/100)) :
    let T:=r B f w 0 1
    let v:=orbit B f w 3
    (T=14/100→8/100≤v.X f B/B) ∧ (T=37/100→v.X f B/B≤ -8/100) ∧
    (|v.X f B|≤8 → (v.E-w.E)∈Icc (-(2752/1000)*f.δ) (-(2748/1000)*f.δ) ∧
      (W v f-W w f)∈Icc (2610/100*f.δ) (2615/100*f.δ)) :=by
  intro T v
  let q:=r B f w 1 2
  let K:=f.K+f.b/f.a
  obtain ⟨M,Y,E,err⟩:=comparison b tiny G.axial G.coupling G.cross G.norm h G.pitch raw
  have d0 : 0≤f.d:=by linarith only [G.coupling.1]
  have tf:=mul_le_mul G.coupling.2 t.2 (by linarith only [t.1]) (by norm_num : 0≤(75001/100000:ℝ))
  have neg : (orbit B f w 1).third f ≤ -1/1000 :=by linarith only [(abs_le.mp M).2,wp,G.cross.1,tf]
  have ql : (999999/1000000:ℝ)≤q :=by
    have eq:=hot (by linarith only [b]:0≤B) neg
    change 1-exp (-B/1000)≤q at eq
    linarith only [eq,noise]
  have qu : q≤1:=(Reset.probabilities B f (orbit B f w 1) 2).2
  have dq1:=mul_le_mul_of_nonneg_left qu d0
  have dq0:=mul_le_mul G.coupling.1 ql (by norm_num) d0
  change |v.X f B/B-(2*f.a-1-T-f.d*q)|≤_ at Y
  refine ⟨fun eq=>by linarith only [eq,(abs_le.mp Y).1,dq1,G.coupling.2,G.axial.1],
    fun eq=>by linarith only [eq,(abs_le.mp Y).2,dq0,G.axial.2],?_⟩
  intro next
  have bp:0<B:=by linarith only [b]
  have ratio : |v.X f B/B|≤1/10^7:=by rw [abs_div,abs_of_pos bp,div_le_iff₀ bp];linarith only [next,b]
  have tl : (2499/10000:ℝ)≤T:=by linarith only [(abs_le.mp Y).1,(abs_le.mp ratio).2,dq1,G.coupling.2,G.axial.1]
  have tu : T≤2501/10000:=by linarith only [(abs_le.mp Y).2,(abs_le.mp ratio).1,dq0,G.axial.2]
  have dp : 0≤f.δ:=by linarith only [G.scale.1,G.scale.2]
  let e:=e₂ (r B f w)-4*e₃ (r B f w)
  change v.E=w.E+f.δ*(1+T-4*q+e) at E
  change |e|≤1/1000 at err
  have r0 : -(2752/1000:ℝ)≤1+T-4*q+e :=by linarith only [tl,qu,(abs_le.mp err).1]
  have r1 : 1+T-4*q+e≤ -(2748/1000:ℝ) :=by linarith only [tu,ql,(abs_le.mp err).2]
  have bounds : v.E-w.E∈Icc (-(2752/1000)*f.δ) (-(2748/1000)*f.δ) :=by
    constructor <;> nlinarith only [E,mul_le_mul_of_nonneg_left r0 dp,mul_le_mul_of_nonneg_left r1 dp]
  have ht:=height f B w 3 G.scale.1
  change w.h≤v.h ∧ v.h≤w.h+(3:ℝ)*f.s at ht
  have t0:0≤K:=by dsimp [K];linarith only [G.tilt.1]
  have diff : W v f-W w f=v.h-w.h+K*(w.E-v.E) :=by dsimp only [W,K];ring
  have ne0 : (2748/1000)*f.δ≤w.E-v.E :=by linarith only [bounds.2]
  have ne1 : w.E-v.E≤(2752/1000)*f.δ :=by linarith only [bounds.1]
  have low:=mul_le_mul G.tilt.1 ne0 (mul_nonneg (by norm_num) dp) t0
  have high:=mul_le_mul G.tilt.2 ne1 (by linarith only [ne0,dp]) (by norm_num)
  change _≤K*(w.E-v.E) at low
  change K*(w.E-v.E)≤_ at high
  exact ⟨bounds,by constructor <;> linarith only [diff,ht.1,ht.2,low,high,G.scale.2,dp]⟩

end LogisticUniformCollision.ShortSeed
