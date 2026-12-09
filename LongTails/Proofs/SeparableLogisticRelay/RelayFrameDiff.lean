import LongTails.Proofs.SeparableLogisticRelay.RelaySeedCorridor
import LongTails.Proofs.SeparableLogisticRelay.RelayScoreLip
namespace LogisticUniformCollision.Param
open Replay LogisticUniformRelay Set RelayLip
lemma shape_secant {N c e v:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤μ) (vp:|v|≤μ):
    let f:=frame N c e;let g:=frame N c v
    |f.δ-g.δ|≤|e-v|/N ∧ f.θ=g.θ ∧
      |f.s-g.s|≤|f.δ-g.δ| ∧ ∀i j,|gram f i j-gram g i j|≤100*|e-v|/N:=by
  intro f g
  have np:0<N:=by linarith only [n]
  obtain ⟨fd,_,fx,_,_,fs,_,_,_,fc⟩:=main n cp ep
  obtain ⟨gd,_,gx,_,_,gs,_,_,_,gc⟩:=main n cp vp
  change 0<f.δ at fd;change 0<g.δ at gd
  have δ:f.δ-g.δ=(e-v)/N:=by dsimp [f,g,frame];ring
  have dd:|f.δ-g.δ|=|e-v|/N:=by rw [δ,abs_div,abs_of_pos np]
  have θ:f.θ=g.θ:=rfl
  let A:=(1+f.θ+8)^2
  have num:0≤A:=sq_nonneg _
  have upper:A≤100:=by
    have t: f.θ≤3/4:=(main n cp ep).2.2.2.1.2
    have l:(74/100:ℝ)≤f.θ:=(main n cp ep).2.2.2.1.1
    dsimp only [A];nlinarith only [mul_nonneg (show 0≤10-(1+f.θ+8) by linarith only [t]) (show 0≤10+(1+f.θ+8) by linarith only [l])]
  have F:100≤c*f.δ-2:=by nlinarith only [mul_le_mul_of_nonneg_right cp fd.le,fx]
  have G:100≤c*g.δ-2:=by nlinarith only [mul_le_mul_of_nonneg_right cp gd.le,gx]
  have fn: c*f.δ-2≠0:=by linarith only [F]
  have gn: c*g.δ-2≠0:=by linarith only [G]
  have fs':f.s=A*f.δ/(c*f.δ-2):=by change A/(c-2/f.δ)=_;field_simp [fd.ne',fn]
  have gs':g.s=A*g.δ/(c*g.δ-2):=by change A/(c-2/g.δ)=_;field_simp [gd.ne',gn]
  have diff:(f.s-g.s)*((c*f.δ-2)*(c*g.δ-2))= -2*A*(f.δ-g.δ):=by
    have eF:=(eq_div_iff fn).mp fs';have eG:=(eq_div_iff gn).mp gs'
    linear_combination (c*g.δ-2)*eF-(c*f.δ-2)*eG
  have denom:(100:ℝ)*100≤(c*f.δ-2)*(c*g.δ-2):=mul_le_mul F G (by norm_num) (by linarith only [F])
  have ds:|f.s-g.s|≤|f.δ-g.δ|:=by
    have abs:=congrArg (fun x:ℝ=>|x|) diff
    change |(f.s-g.s)*((c*f.δ-2)*(c*g.δ-2))|=|(-2*A)*(f.δ-g.δ)| at abs
    rw [abs_mul (f.s-g.s) _,abs_of_nonneg (show 0≤(c*f.δ-2)*(c*g.δ-2) by linarith only [denom]),
      abs_mul (-2*A) (f.δ-g.δ),abs_mul (-2) A,abs_of_nonneg num] at abs
    rw [show |(-2:ℝ)|=2 by norm_num] at abs
    nlinarith only [abs,mul_le_mul_of_nonneg_right denom (abs_nonneg (f.s-g.s)),mul_le_mul_of_nonneg_right upper (abs_nonneg (f.δ-g.δ)),abs_nonneg (f.δ-g.δ)]
  have a: |f.a-g.a|=|f.δ-g.δ|:=by dsimp only [Frame.a];rw [show (1-f.δ)-(1-g.δ)= -(f.δ-g.δ) by ring,abs_neg]
  have b: |f.b-g.b|=4*|f.δ-g.δ|:=by
    change |f.θ+4*f.δ-(g.θ+4*g.δ)|=_
    rw [θ,show g.θ+4*f.δ-(g.θ+4*g.δ)=4*(f.δ-g.δ) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have d:|f.d-g.d|≤5*|f.δ-g.δ|:=by
    have th:|f.θ|≤1:=abs_le.mpr ⟨by linarith only [(main n cp ep).2.2.2.1.1],by linarith only [(main n cp ep).2.2.2.1.2]⟩
    have d1:=product_change th (le_refl |g.a|) (show |f.θ-g.θ|≤0 by rw [θ,sub_self,abs_zero]) a.le
    have d2:=diff_sub d1 (show |4*f.δ-4*g.δ|≤4*|f.δ-g.δ| by rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)])
    change |f.a*f.θ-4*f.δ-(g.a*g.θ-4*g.δ)|≤_
    rw [mul_comm f.a,mul_comm g.a];nlinarith only [d2]
  have z:|f.z-g.z|≤41*|f.δ-g.δ|:=by
    have av:|f.a|≤1:=(abs_of_nonneg (by linarith only [fc.aa.1])).le.trans fc.aa.2
    have av':|g.a|≤1:=(abs_of_nonneg (by linarith only [gc.aa.1])).le.trans gc.aa.2
    have bv:|f.b|≤1:=by rw [abs_of_nonneg (by linarith only [fc.bb.1])];linarith only [fc.bb.2]
    have bv':|g.b|≤1:=by rw [abs_of_nonneg (by linarith only [gc.bb.1])];linarith only [gc.bb.2]
    have ab:=product_change av av' a.le a.le
    have bb:=product_change bv bv' b.le b.le
    have eq:f.z-g.z=(f.b*f.b-g.b*g.b)-16*(f.a*f.a-g.a*g.a)+(f.s-g.s):=by change (f.b^2+4^2*(1-f.a^2)+f.s)-(g.b^2+4^2*(1-g.a^2)+g.s)=_;ring
    have ZZ:=abs_sub (f.b*f.b-g.b*g.b) (16*(f.a*f.a-g.a*g.a))
    rw [abs_mul (16:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤16)] at ZZ
    rw [eq];apply (abs_add_le _ _).trans;nlinarith only [ZZ,ab,bb,ds]
  refine ⟨dd.le,θ,ds,?_⟩
  intro i j
  rw [show 100*|e-v|/N=100*|f.δ-g.δ| by rw [dd];ring]
  fin_cases i <;> fin_cases j <;> (first
    | change |(1:ℝ)-1|≤_
    | change |-f.a- -g.a|≤_
    | change |-f.b- -g.b|≤_
    | change |f.d-g.d|≤_
    | change |f.z-g.z|≤_)
  all_goals try simp only [sub_self,abs_zero,neg_sub_neg,abs_sub_comm g.a f.a,abs_sub_comm g.b f.b]
  all_goals nlinarith only [a,b,d,z,abs_nonneg (f.δ-g.δ)]
end LogisticUniformCollision.Param
