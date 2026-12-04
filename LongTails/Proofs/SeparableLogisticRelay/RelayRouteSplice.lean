import LongTails.Proofs.SeparableLogisticRelay.RelayRouteArrival
import LongTails.Proofs.SeparableLogisticRelay.RelayRouteLive
import LongTails.Proofs.SeparableLogisticRelay.RelaySplice
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma reaches_center {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c):
    ∃(j:ℕ) (ref:ℝ) (adr:ℕ→Bool),
    span (fun e=>(B*(P B c e (j+1)).lam+1)/2) (fun e=>
      past B c (j+1) adr e ∧ |e-ref|≤1/B ∧
      |B*(P B c e (j+1)).E-B*(P B c ref j).E|≤1/50 ∧
      -(68/100:ℝ)*Real.log B≤B*(P B c e (j+1)).E ∧ B*(P B c e (j+1)).E≤ -(64/100:ℝ)*Real.log B ∧
      (P B c e (j+1)).h∈Icc (16/100:ℝ) (20/100)):=by
  obtain ⟨m,ref,adr,band⟩:=reaches large lg cp
  let j:=epoch (count B) m
  let f:=F B c;let p:=fun e=>P B c e j
  let ok:=fun e=>past B c j adr e ∧ Good B c e j m ∧ -(67/100)*Real.log B≤B*(p e).E ∧ B*|(p e).E-(p ref).E|≤1/1000 ∧ |e-ref|≤1/B
  let ad:=fun i=>if i<j then adr i else true
  have S:span (fun e=>((p e).X (f e) B+8)/16) ok:=band
  have co (x:ℝ) (h:ok x):Corridor B (f x) (p x):=by simpa only [Nat.add_zero] using guarded_block large lg cp h.2.1 0 (by decide)
  obtain ⟨cf,cw⟩:=functions large cp
  obtain ⟨a,b,ab,rng,v⟩:=splice f p cf (cw j) ok co S true
  have last (x:ℝ): P B c x (j+1)=orbit B (f x) (p x) 3:=following B c x j 1
  refine ⟨j,ref,ad,a,b,ab,?_,?_⟩
  · simpa only [last] using rng
  intro x hx
  obtain ⟨⟨⟨O,raw⟩,act⟩,inrng⟩:=v x hx
  change ok x at O
  have hist:=O.1
  let w:=p x;let t:=P B c x (j+1)
  have spec:t=orbit B (f x) w 3:=last x
  have C:=co x O
  have d:=energy_drift B (f x) w C.pitch C.delta.1 3
  have pos:0<B:=by linarith only [large]
  have pitch:B*(f x).δ≤1/1000:=(coefficients large cp (clamp x)).1
  have gap:|B*t.E-B*w.E|≤12/1000:=by
    rw [←mul_sub,abs_mul,abs_of_pos pos]
    rw [←spec] at d
    change |t.E-w.E|≤(3:ℝ)*(4*(f x).δ) at d
    nlinarith only [mul_le_mul_of_nonneg_left d pos.le,pitch]
  have y0:-(67/100)*Real.log B≤B*w.E:=O.2.2.1
  have y1:B*w.E≤ -(65/100)*Real.log B:=O.2.1.below
  have hh:=height (f x) B w 3 C.axial
  rw [←spec] at hh
  change w.h≤t.h ∧ t.h≤w.h+(3:ℝ)*(f x).s at hh
  have small:= (setup large cp (clamp x)).1.scale.2
  change (f x).s≤(f x).δ at small
  have neg:w.E≤0:=C.energy.2
  have log:Real.log B≤B/500:=by
    have z:=Real.log_le_sub_one_of_pos (div_pos pos (by norm_num:(0:ℝ)<1000))
    rw [Real.log_div pos.ne' (by norm_num)] at z
    linarith only [z,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<1000),large]
  have E:-(1/500:ℝ)≤w.E:=by apply (mul_le_mul_iff_right₀ pos).mp;nlinarith only [y0,log,lg]
  have aa:0<(f x).a:=by linarith only [C.angle1.1]
  have up:(f x).b/(f x).a≤2:=(div_le_iff₀ aa).mpr (by linarith only [C.angle2.2,C.angle1.1])
  have lo:0≤(f x).b/(f x).a:=div_nonneg (by linarith only [C.angle2.1]) aa.le
  have rat:(f x).K+(f x).b/(f x).a∈Icc (0:ℝ) 11:=⟨by linarith only [lo,C.coeff.kk.1],by linarith only [up,C.coeff.kk.2]⟩
  have center:=O.2.1.center
  change w.h-((f x).K+(f x).b/(f x).a)*w.E∈Icc _ _ at center
  have h:t.h∈Icc (16/100:ℝ) (20/100):=by
    constructor
    · nlinarith only [center.1,hh.1,mul_le_mul_of_nonneg_left E rat.1,rat.2]
    · nlinarith only [center.2,hh.2,mul_nonpos_of_nonneg_of_nonpos rat.1 neg,small,C.delta.2]
  refine ⟨⟨⟨hist.1,hist.2.1,?_⟩,O.2.2.2.2,?_,?_,?_,h⟩,by simpa only [last] using inrng⟩
  · intro i hi
    by_cases old:i<j
    · simpa only [ad,ite_eq_left old] using hist.2.2 i old
    · have e:i=j:=by omega
      subst i
      refine ⟨C,raw,?_⟩
      simpa [ad,f,p] using act
  · have d:=O.2.2.2.1
    have eq:|B*w.E-B*(p ref).E|≤1/1000:=by rw [←mul_sub,abs_mul,abs_of_pos pos];exact d
    have v:=abs_sub_le (B*t.E) (B*w.E) (B*(p ref).E)
    linarith only [v,eq,gap]
  · linarith only [y0,lg,(abs_le.mp gap).1]
  · linarith only [y1,lg,(abs_le.mp gap).2]
end LogisticUniformCollision.Param.Route
