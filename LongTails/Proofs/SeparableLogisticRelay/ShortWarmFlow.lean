import LongTails.Proofs.SeparableLogisticRelay.ShortWarmFit

namespace LogisticUniformCollision.ShortSeed

open Replay Warm Real Set

noncomputable def force (hi:Bool) (f:Frame) (y:ℝ) := 1+pivot hi f y-4*dose hi f y
noncomputable def drag (hi:Bool) (f:Frame) (y:ℝ) :=
  f.s*dose hi f y-(f.K+f.b/f.a)*f.δ*force hi f y

lemma flow_accuracy {B:ℝ} {f:Frame} {w:State} (big:10^8≤B) (G:LowGeometry f)
    (h:Near B f w (1/B)) (noise:exp (-B/1000)≤1/B) (cold:W w f≤19/100)
    (raw:|w.X f B|≤8) (out:|(orbit B f w 3).X f B|≤8) (hi:Bool)
    (branch:r B f w 0 1∈Icc (if hi then 55/100 else 14/100:ℝ) (if hi then 86/100 else 37/100)) :
    let v:=orbit B f w 3
    |v.E-w.E-f.δ*force hi f (W w f)|≤450*f.δ/B ∧
    |W v f-W w f-drag hi f (W w f)|≤5000*f.δ/B :=by
  intro v
  let q:=r B f w 1 2;let t:=r B f w 0 1;let e:=e₂ (r B f w);let g:=e₃ (r B f w)
  let p:=pivot hi f (W w f);let z:=dose hi f (W w f)
  have bp:0<B:=by linarith only [big]
  have nn:0≤1/B:=by positivity
  have dp:0≤f.δ:=by linarith only [G.scale.1,G.scale.2]
  obtain ⟨tip,dose'⟩:=estimated big G h noise cold raw out hi branch
  change |t-p|≤40/B at tip;change |q-z|≤100/B at dose'
  obtain ⟨_,me,mh⟩:=three w f B
  rw [G.pitch] at me
  change v.E=w.E+f.δ*(1+t-4*q+e-4*g) at me
  change v.h=w.h+f.s*(q+g) at mh
  obtain ⟨_,eb,ge⟩:=error_box h
  change |e|≤2*(1/B) at eb;change g∈Icc 0 (2*(1/B)) at ge
  have ef:|1+t-4*q+(e-4*g)-(1+p-4*z)|≤450/B:=by
    simp only [div_eq_mul_inv,one_mul] at tip dose' eb ge nn ⊢
    rw [abs_le];constructor <;>
      linarith only [(abs_le.mp tip).1,(abs_le.mp tip).2,(abs_le.mp dose').1,(abs_le.mp dose').2,(abs_le.mp eb).1,(abs_le.mp eb).2,ge.1,ge.2,nn]
  have hf:|q+g-z|≤102/B:=by
    simp only [div_eq_mul_inv,one_mul] at dose' ge ⊢
    rw [abs_le];constructor <;> linarith only [(abs_le.mp dose').1,(abs_le.mp dose').2,ge.1,ge.2,inv_pos.mpr bp]
  have de:v.E-w.E-f.δ*force hi f (W w f)=f.δ*(1+t-4*q+(e-4*g)-(1+p-4*z)):=by
    rw [me];dsimp only [force,p,z];ring
  have energy:|v.E-w.E-f.δ*force hi f (W w f)|≤450*f.δ/B:=by
    rw [de,abs_mul,abs_of_nonneg dp];apply (mul_le_mul_of_nonneg_left ef dp).trans_eq;ring
  have he:v.h-w.h-f.s*z=f.s*(q+g-z):=by rw [mh];ring
  have height:|v.h-w.h-f.s*z|≤102*f.δ/B:=by
    rw [he,abs_mul,abs_of_nonneg G.scale.1]
    have sm:f.s≤f.δ:=by linarith only [G.scale.2,dp]
    apply (mul_le_mul sm hf (abs_nonneg _) dp).trans_eq;ring
  let K:=f.K+f.b/f.a
  have ku:|K|≤10:=by rw [abs_le];constructor <;> dsimp [K] <;> linarith only [G.tilt.1,G.tilt.2]
  have final:W v f-W w f-drag hi f (W w f)=(v.h-w.h-f.s*z)-K*(v.E-w.E-f.δ*force hi f (W w f)):=by
    dsimp only [W,drag,z,K];ring
  refine ⟨energy,?_⟩
  rw [final];apply (abs_sub _ _).trans
  rw [abs_mul]
  have lp:=mul_le_mul ku energy (abs_nonneg _) (by norm_num : (0:ℝ)≤10)
  have sign:=mul_nonneg dp (inv_pos.mpr bp).le
  simp only [div_eq_mul_inv] at height lp ⊢
  nlinarith only [height,lp,sign]

end LogisticUniformCollision.ShortSeed
