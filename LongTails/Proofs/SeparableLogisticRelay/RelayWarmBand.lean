import LongTails.Proofs.SeparableLogisticRelay.RelayInput
import LongTails.Proofs.SeparableLogisticRelay.RelayCapture
namespace LogisticUniformCollision.Warm
open Replay Set
structure Corridor (B:ℝ) (f:Frame) (w:State):Prop where
  large:10^8≤B
  logarithm:220≤Real.log B
  thermal:B*w.E≤ -(3/5)*Real.log B
  noise:Real.exp (-B/1000)≤1/1000000
  angle1:f.a∈Icc (99999/100000:ℝ) 1
  angle2:f.b∈Icc (74999/100000:ℝ) (75001/100000)
  connection:f.d∈Icc (74999/100000:ℝ) (75001/100000)
  radius:f.z∈Icc (0:ℝ) 1
  coeff:Coeff f
  pitch:f.k=4
  theta:f.θ∈Icc (74/100:ℝ) (3/4)
  delta:f.δ∈Icc (0:ℝ) (1/1000000)
  axial:0≤f.s
  height:0≤w.h
  energy:w.E∈Icc (-3/100:ℝ) 0
  center:W w f∈Icc (187/1000:ℝ) (188/1000)
lemma corridor_near {B:ℝ} {f:Frame} {w:State} (H:Corridor B f w) (raw:|w.X f B|≤8)
    (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)): Near B f w (1/1000000):=by
  have b:0<B:=by linarith only [H.large]
  have ain:f.a∈Icc (99/100:ℝ) 1:=⟨by linarith only [H.angle1.1],H.angle1.2⟩
  have bin:f.b∈Icc (0:ℝ) 1:=⟨by linarith only [H.angle2.1],by linarith only [H.angle2.2]⟩
  obtain ⟨first,third⟩:=input b H.logarithm ain bin H.thermal raw H.large H.center
  have chart:f.a*w.lam=w.E+w.X f B/B:=by dsimp only [State.X,State.second];field_simp [b.ne'];ring
  have mag:|w.X f B/B|≤1/1000000:=by rw [abs_div,abs_of_pos b,div_le_iff₀ b];nlinarith only [H.large,raw]
  have f0:0<f.a:=by linarith only [ain.1]
  have lam:w.lam∈Icc (-31/1000:ℝ) (1/1000):=by
    constructor
    · apply (mul_le_mul_iff_right₀ f0).mp;rw [chart]
      nlinarith only [(abs_le.mp mag).1,H.energy.1,ain.1]
    · apply (mul_le_mul_iff_right₀ f0).mp;rw [chart]
      nlinarith only [(abs_le.mp mag).2,H.energy.2,ain.1]
  have small:1-r B f w 0 0≤1/1000000:=by
    by_contra! way
    nlinarith only [first,mul_lt_mul_of_pos_left way b,H.large]
  exact near H.coeff b.le H.noise (by norm_num) H.pitch H.theta H.delta H.axial H.height
    ⟨H.energy.1,by linarith only [H.energy.2]⟩ lam small ((cold b.le third).trans H.noise) t
lemma corridor_edges {B:ℝ} {f:Frame} {w:State} (H:Corridor B f w) (raw:|w.X f B|≤8)
    (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)):
    let T:=r B f w 0 1;let Y:=(orbit B f w 3).X f B/B
    (T=14/100→8/100≤Y) ∧ (T=37/100→Y≤ -8/100) ∧ (T=55/100→Y≤ -8/100) ∧ (T=86/100→8/100≤Y):=by
  exact true_edges H.large (by norm_num) (H.noise.trans (by norm_num)) H.angle1 H.connection H.angle2 H.radius
    (corridor_near H raw t) H.pitch raw H.center t
end LogisticUniformCollision.Warm
