import LongTails.Proofs.SeparableLogisticRelay.ShortWarmPerturb
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmFlow

namespace LogisticUniformCollision.ShortSeed

open Replay Warm Real Set

lemma forces {f g:Frame} {r W Y:ℝ} (F:LowGeometry f) (G:LowGeometry g) (params:Matching f g r)
    (y:Y∈Icc (0:ℝ) (19/100)) (hi:Bool) :
    |force hi f W-force hi g Y|≤18*|W-Y|+170*r ∧
    |drag hi f W-drag hi g Y|≤200*f.δ*|W-Y|+2000*f.δ*r :=by
  have rp:0≤r:=(abs_nonneg _).trans params.cross
  have dp:0≤f.δ:=by linarith only [F.scale.1,F.scale.2]
  obtain ⟨p,q⟩:=fractions F G params y hi
  have a:|force hi f W-force hi g Y|≤18*|W-Y|+170*r:=by
    dsimp only [force];rw [abs_le];constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,(abs_le.mp q).1,(abs_le.mp q).2]
  obtain ⟨pb,qb⟩:=nominal_box G y hi
  have z:|force hi g Y|≤27:=by dsimp only [force];rw [abs_le];constructor <;> linarith only [(abs_le.mp pb).1,(abs_le.mp pb).2,(abs_le.mp qb).1,(abs_le.mp qb).2]
  let K:=f.K+f.b/f.a;let T:=g.K+g.b/g.a
  have ku:|K|≤10:=by rw [abs_le];constructor <;> dsimp only [K] <;> linarith only [F.tilt.1,F.tilt.2]
  have height:|(f.s-g.s)*dose hi g Y|≤f.δ*r*6:=by rw [abs_mul];exact mul_le_mul params.height qb (abs_nonneg _) (mul_nonneg dp rp)
  have s2:|f.s*(dose hi f W-dose hi g Y)|≤f.δ*(4*|W-Y|+40*r):=by
    rw [abs_mul,abs_of_nonneg F.scale.1];exact mul_le_mul (by linarith only [F.scale.2,dp]) q (abs_nonneg _) dp
  have qk:|(K-T)*force hi g Y|≤3*r*27:=by
    rw [abs_mul];exact mul_le_mul params.tilt z (abs_nonneg _) (mul_nonneg (by norm_num) rp)
  have k2:|K*(force hi f W-force hi g Y)|≤10*(18*|W-Y|+170*r):=by
    rw [abs_mul];exact mul_le_mul ku a (abs_nonneg _) (by norm_num)
  have hz:|f.s*dose hi f W-g.s*dose hi g Y|≤f.δ*r*6+f.δ*(4*|W-Y|+40*r):=by
    rw [show f.s*dose hi f W-g.s*dose hi g Y=(f.s-g.s)*dose hi g Y+f.s*(dose hi f W-dose hi g Y) by ring]
    exact (abs_add_le ..).trans (add_le_add height s2)
  have kz:|K*force hi f W-T*force hi g Y|≤3*r*27+10*(18*|W-Y|+170*r):=by
    rw [show K*force hi f W-T*force hi g Y=(K-T)*force hi g Y+K*(force hi f W-force hi g Y) by ring]
    exact (abs_add_le ..).trans (add_le_add qk k2)
  have zz:drag hi f W-drag hi g Y=f.s*dose hi f W-g.s*dose hi g Y-f.δ*(K*force hi f W-T*force hi g Y):=by
    dsimp only [drag,K,T];rw [←params.pitch];ring
  refine ⟨a,?_⟩
  rw [zz];apply (abs_sub _ _).trans;rw [abs_mul,abs_of_nonneg dp]
  nlinarith only [hz,mul_le_mul_of_nonneg_left kz dp,mul_nonneg dp rp,mul_nonneg dp (abs_nonneg (W-Y))]

lemma compare_step {B:ℝ} {f g:Frame} {w:State} {E Y:ℝ} (big:10^8≤B) (F:LowGeometry f) (G:LowGeometry g)
    (params:Matching f g (1/B)) (box:Y∈Icc (0:ℝ) (19/100)) (noise:exp (-B/1000)≤1/B)
    (h:Near B f w (1/B)) (cold:W w f≤19/100) (raw:|w.X f B|≤8)
    (out:|(orbit B f w 3).X f B|≤8) (hi:Bool)
    (branch:r B f w 0 1∈Icc (if hi then 55/100 else 14/100:ℝ) (if hi then 86/100 else 37/100)) :
    let v:=orbit B f w 3
    |v.E-(E+g.δ*force hi g Y)|+|W v f-(Y+drag hi g Y)| ≤
      (1+300*f.δ)*(|w.E-E|+|W w f-Y|)+10000*f.δ/B :=by
  intro v
  obtain ⟨a,b⟩:=flow_accuracy big F h noise cold raw out hi branch
  obtain ⟨c,d⟩:=forces F G params box hi
  have dp:0≤f.δ:=by linarith only [F.scale.1,F.scale.2]
  have p:0<B:=by linarith only [big]
  have shr {x y z:ℝ}:|x+y+z|≤|x|+|y|+|z|:=(abs_add_le ..).trans (add_le_add (abs_add_le x y) (le_refl |z|))
  have e:v.E-(E+g.δ*force hi g Y)=(v.E-w.E-f.δ*force hi f (W w f))+(w.E-E)+f.δ*(force hi f (W w f)-force hi g Y):=by rw [←params.pitch];ring
  have w':W v f-(Y+drag hi g Y)=(W v f-W w f-drag hi f (W w f))+(W w f-Y)+(drag hi f (W w f)-drag hi g Y):=by ring
  rw [e,w'];apply (add_le_add shr shr).trans
  rw [abs_mul,abs_of_nonneg dp]
  change |v.E-w.E-f.δ*force hi f (W w f)|≤_ at a
  change |W v f-W w f-drag hi f (W w f)|≤_ at b
  have t:=mul_le_mul_of_nonneg_left c dp
  simp only [div_eq_mul_inv,one_mul] at a b d t ⊢
  nlinarith only [a,b,d,t,mul_nonneg dp (abs_nonneg (w.E-E)),mul_nonneg dp (abs_nonneg (W w f-Y)),mul_nonneg dp (inv_pos.mpr p).le]

end LogisticUniformCollision.ShortSeed
