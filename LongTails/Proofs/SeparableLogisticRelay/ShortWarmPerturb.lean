import LongTails.Proofs.SeparableLogisticRelay.ShortWarmFit

namespace LogisticUniformCollision.ShortSeed

open Real Set

structure Matching (f g:Frame) (r:ℝ) : Prop where
  axial : f.a=g.a
  pitch : f.δ=g.δ
  cross : |f.b-g.b|≤r
  coupling : |f.d-g.d|≤r
  tilt : |(f.K+f.b/f.a)-(g.K+g.b/g.a)|≤3*r
  height : |f.s-g.s|≤f.δ*r

lemma nominal_box {f:Frame} (G:LowGeometry f) {W:ℝ} (w:W∈Icc (0:ℝ) (19/100)) (hi:Bool):
    |pivot hi f W|≤2 ∧ |dose hi f W|≤6 :=by
  have d:0<f.d:=by linarith only [G.coupling.1]
  cases hi with
  | false =>
    simp only [pivot,dose,Bool.false_eq_true,ite_false];constructor
    · rw [abs_le];constructor <;> linarith only [G.axial.1,G.axial.2,G.coupling.1,G.coupling.2]
    · norm_num
  | true =>
    have p:|pivot true f W|≤2:=by dsimp [pivot];rw [abs_div,abs_of_pos d,div_le_iff₀ d,abs_le];constructor <;>
      linarith only [G.cross.1,G.cross.2,G.coupling.1,w.1,w.2]
    refine ⟨p,?_⟩
    change |(2*f.a-1-pivot true f W)/f.d|≤6
    rw [abs_div,abs_of_pos d,div_le_iff₀ d,abs_le];constructor <;> linarith only [G.coupling.1,G.axial.1,G.axial.2,(abs_le.mp p).1,(abs_le.mp p).2]

lemma fractions {f g:Frame} {r W Y:ℝ} (F:LowGeometry f) (G:LowGeometry g) (match':Matching f g r)
    (y:Y∈Icc (0:ℝ) (19/100)) (hi:Bool) :
    |pivot hi f W-pivot hi g Y|≤2*|W-Y|+10*r ∧
    |dose hi f W-dose hi g Y|≤4*|W-Y|+40*r :=by
  have rp:0≤r:=(abs_nonneg _).trans match'.cross
  have dw:0≤|W-Y|:=abs_nonneg _
  have fd:0<f.d:=by linarith only [F.coupling.1]
  have gd:0<g.d:=by linarith only [G.coupling.1]
  obtain ⟨pb,qb⟩:=nominal_box G y hi
  cases hi with
  | false =>
    simp only [pivot,dose,Bool.false_eq_true,ite_false,match'.axial,sub_self,abs_zero]
    have same:2*g.a-1-f.d-(2*g.a-1-g.d)= -(f.d-g.d):=by ring
    rw [same,abs_neg];constructor <;> linarith only [match'.coupling,rp,dw]
  | true =>
    let p:=pivot true f W;let t:=pivot true g Y;let q:=dose true f W;let v:=dose true g Y
    have ep:f.d*p=f.b-W:=by change f.d*((f.b-W)/f.d)=_;field_simp [fd.ne']
    have et:g.d*t=g.b-Y:=by change g.d*((g.b-Y)/g.d)=_;field_simp [gd.ne']
    have eq:f.d*q=2*f.a-1-p:=by change f.d*((2*f.a-1-p)/f.d)=_;field_simp [fd.ne']
    have ev:g.d*v=2*g.a-1-t:=by change g.d*((2*g.a-1-t)/g.d)=_;field_simp [gd.ne']
    have A:f.d*(p-t)=(f.b-g.b)-(W-Y)-(f.d-g.d)*t:=by linear_combination ep-et
    have D:f.d*(q-v)= -(p-t)-(f.d-g.d)*v:=by rw [match'.axial] at eq;linear_combination eq-ev
    have pq:|(f.d-g.d)*t|≤r*2:=by rw [abs_mul];exact mul_le_mul match'.coupling pb (abs_nonneg _) rp
    have qq:|(f.d-g.d)*v|≤r*6:=by rw [abs_mul];exact mul_le_mul match'.coupling qb (abs_nonneg _) rp
    have dr:|f.d*(p-t)|≤|W-Y|+3*r:=by
      rw [A];apply (abs_sub _ _).trans
      linarith only [abs_sub (f.b-g.b) (W-Y),match'.cross,pq]
    rw [abs_mul,abs_of_pos fd] at dr
    have pt:|p-t|≤2*|W-Y|+10*r:=by nlinarith only [mul_le_mul_of_nonneg_right F.coupling.1 (abs_nonneg (p-t)),dr,dw,rp]
    have dq:|f.d*(q-v)|≤2*|W-Y|+16*r:=by rw [D];apply (abs_sub _ _).trans;rw [abs_neg];linarith only [pt,qq]
    rw [abs_mul,abs_of_pos fd] at dq
    exact ⟨pt,by nlinarith only [mul_le_mul_of_nonneg_right F.coupling.1 (abs_nonneg (q-v)),dq,dw,rp]⟩

end LogisticUniformCollision.ShortSeed
