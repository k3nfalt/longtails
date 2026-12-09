import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveGeometry
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm HighPulse LongTails.Proofs.SeparableLogisticBoxInverse
noncomputable def active (side:Bool) (B:ℝ) (f:Frame) (Z h q:ℝ):=chart side f Z h (odds q/B)
structure Local (side:Bool) (B ν:ℝ) (f:Frame) (Z h v:ℝ):Prop where
  shot: let w:=active side B f Z h (pureQ Z v);Q side B f w=pureQ Z v
  left: let w:=active side B f Z h (pureQ Z v);v=0→f.δ/10000≤ read (!side) f (realStep B f w)
  right: let w:=active side B f Z h (pureQ Z v);v=1→ read (!side) f (realStep B f w)≤ -(f.δ/10000)
  height:let w:=active side B f Z h (pureQ Z v); (realStep B f w).h-h∈Icc 0 (f.s*ν)
  force:let w:=active side B f Z h (pureQ Z v)
        |tilt f (realStep B f w)-Z-(if side then 0 else f.δ*pureQ Z v)|≤4*ν*f.δ
lemma unit_step {B ν Z h v:ℝ} {f:Frame} (A:Env B ν f) (tight:exp (-(B*(f.δ/10000)))≤ν)
    (side:Bool) (sel:v∈Icc (0:ℝ) 1) (zr:Z∈Icc (f.δ/100) f.δ) (hi:10*f.δ≤h):Local side B ν f Z h v:=by
  let q:=pureQ Z v;let w:=active side B f Z h q
  have dp:=A.delta.1;have du:=A.delta.2;have np:0≤ν:=(exp_pos _).le.trans tight
  obtain ⟨ar,br,_,dr⟩:=factors A.band A.theta ⟨dp.le,du⟩
  have az:0<f.a:=by linarith only [ar.1]
  obtain ⟨rt,tz,wh⟩:=chart_coords az.ne' side Z h (odds q/B)
  change read side f w=odds q/B at rt;change tilt f w=Z at tz;change w.h=h at wh
  obtain ⟨qr,qp,sm⟩:=pure_band A tight zr sel
  have qt:Q side B f w=q:=by rw [response,rt];exact inverse A.positive qp
  obtain ⟨mate,third⟩:=pair_sides A side tz zr (rt ▸ sm) (wh ▸ hi)
  have frozen {x:ℝ} (cold:f.δ/10000≤x):sigmoid (-(B*x))≤ν:=by
    have g:=binary (y:=(0:ℝ)) A.positive.le (Or.inl ⟨rfl,cold⟩);linarith only [(abs_le.mp (g.trans tight)).2]
  have minor:Q (!side) B f w≤ν:=by rw [response];exact frozen (by linarith only [mate.1,zr.1,dp])
  have aux:weights B f w 2≤ν:=frozen (by linarith only [third,dp])
  let γ:=if side then -f.b else f.d
  have angle:|γ|≤1:=by
    cases side
    · exact dr
    · change |(-f.b)|≤1;rw [abs_neg,abs_of_nonneg (by linarith only [br.1]:0≤f.b)];exact br.2
  have ap:0≤weights B f w 2:=(Reset.probabilities ..).1
  have tiny:|γ*weights B f w 2|≤ν:=by rw [abs_mul,abs_of_nonneg ap];simpa using mul_le_mul angle aux ap zero_le_one
  have feed:=feedback side B f w;rw [qt] at feed
  change read (!side) f (realStep B f w)=read (!side) f w-f.a*q+Q (!side) B f w+γ*weights B f w 2 at feed
  have mn:0≤Q (!side) B f w:=(Reset.probabilities ..).1
  have Zp:0≤Z:=by linarith only [zr.1,dp]
  have exact' := Reset.tilted_motion B f w 0
  change tilt f (realStep B f w)-tilt f w=f.δ*(weights B f w 0-(f.k+f.θ)*weights B f w 2) at exact'
  rw [tz,A.theta] at exact'
  have rem:(f.k+3/4)*weights B f w 2∈Icc (0:ℝ) (3*ν):=⟨mul_nonneg (by linarith only [A.band.1]) ap,
    (mul_le_mul (by linarith only [A.band.2] :f.k+3/4≤3) aux ap (by norm_num))⟩
  refine ⟨qt,?_,?_,?_,?_⟩
  · change v=0 → f.δ/10000≤ read (!side) f (realStep B f w);intro lo
    have qa:q=19*Z/10:=by unfold q pureQ;rw [lo];ring
    rw [qa] at feed
    nlinarith only [feed,mate.1,mul_le_mul_of_nonneg_right ar.2 Zp,mn,(abs_le.mp tiny).1,A.small,zr.1,dp]
  · change v=1 → read (!side) f (realStep B f w)≤ -(f.δ/10000);intro up
    have qa:q=21*Z/10:=by unfold q pureQ;rw [up];ring
    rw [qa] at feed
    nlinarith only [feed,mate.2,mul_le_mul_of_nonneg_right ar.1 Zp,minor,(abs_le.mp tiny).2,A.small,zr.1,dp]
  · change w.h+f.s*weights B f w 2-h∈Icc 0 (f.s*ν)
    exact ⟨by nlinarith only [wh,mul_nonneg A.leak.1 ap],by nlinarith only [wh,mul_le_mul_of_nonneg_left aux A.leak.1]⟩
  · change |tilt f (realStep B f w)-Z-_|≤_
    have lo:=mul_nonneg dp.le rem.1;have up:=mul_le_mul_of_nonneg_left rem.2 dp.le
    cases side
    · change weights B f w 0=q at qt;rw [qt] at exact'
      simp only [Bool.false_eq_true,ite_false];rw [abs_le]
      constructor <;> nlinarith only [exact',lo,up,mul_nonneg dp.le np]
    · change weights B f w 0≤ν at minor;have m0:= (Reset.probabilities B f w 0).1
      simp only [ite_true];rw [abs_le]
      constructor <;> nlinarith only [exact',lo,up,mul_le_mul_of_nonneg_left minor dp.le,mul_nonneg dp.le m0,mul_nonneg dp.le np]
end LogisticUniformCollision.HighBox
