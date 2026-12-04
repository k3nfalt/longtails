import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveRegular
import LongTails.Proofs.SeparableLogisticRelay.AdjustableFour
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm HighPulse LongTails.Proofs.SeparableLogisticBoxInverse
lemma reset {B ν Z h v u:ℝ} {f:Frame} (A:Env B ν f) (cold:exp (-(B*(f.δ/10000)))≤ν)
    (pitch:f.k∈Icc (1289/1000:ℝ) (1291/1000)) (sel:v∈Icc (0:ℝ) 1) (sel':u∈Icc (0:ℝ) 1)
    (zr:Z∈Icc (f.δ/50) (3*f.δ/10)) (hi:10*f.δ≤h) (top:h≤1/5):
    let p:=firstOut B f Z h v;let w:=secondNode true B f p u;let q:=secondOut true B f p u
    Z-f.δ/20≤tilt f q ∧ tilt f q≤Z-3*f.δ/100 ∧ q.h-h∈Icc 0 (3*f.s) ∧
    (u=0→f.δ/10000≤q.first) ∧ (u=1→q.first≤ -(f.δ/10000)) ∧
    (∀t<4,∃i,f.δ/100≤weights B f (orbit B f w t) i):=by
  intro p w q;have d:=A.delta;have dp:=d.1;have sp:=A.leak.1
  obtain ⟨rg,lo,up,pr,_,_,_⟩:=opening A cold sel zr hi
  change tilt f p∈Icc _ _ at rg;change (1+18*f.δ/10)*Z≤tilt f p at lo;change tilt f p≤(1+22*f.δ/10)*Z at up
  change p.h-h∈Icc _ _ at pr
  let z:=tilt f p;let q₂:=knob false 0 u;let ξ:=odds q₂/B;let pp:=weights B f w
  obtain ⟨ar,_,_,_⟩:=factors A.band A.theta ⟨dp.le,d.2⟩
  have az:0<f.a:=by linarith only [ar.1]
  obtain ⟨rt,tz,wh⟩:=chart_coords az.ne' true z p.h ξ
  change w.second f=ξ at rt;change tilt f w=z at tz;change w.h=p.h at wh
  have qa:q₂∈Icc (18/100:ℝ) (32/100):=(bounds A false sel').2.2.1 rfl
  have qp:q₂∈Ioo (0:ℝ) 1:=⟨by linarith only [qa.1],by linarith only [qa.2]⟩
  have mark:|ξ|≤f.δ/10000:=odds_width A.positive (by linarith only [dp])
    (show q₂∈Icc (1/10:ℝ) (1-1/10) from ⟨by linarith only [qa.1],by linarith only [qa.2]⟩) (cold.trans_lt (by linarith only [A.small,d.2]))
  have dose:pp 1=q₂:=by change sigmoid (-(B*w.second f))=q₂;rw [rt];exact inverse A.positive qp
  obtain ⟨mate,third⟩:=pair_sides A true tz rg (by change |w.second f|≤_;rw [rt];exact mark) (by linarith only [hi,pr.1,wh])
  have frozen {t:ℝ} (hot:f.δ/10000≤t):sigmoid (-(B*t))≤ν:=by have g:=binary (y:=(0:ℝ)) A.positive.le (Or.inl ⟨rfl,hot⟩);linarith only [(abs_le.mp (g.trans cold)).2]
  have ff:pp 0≤ν:=by change sigmoid (-(B*w.first))≤ν;change _≤w.first ∧ _ at mate;exact frozen (by linarith only [mate.1,rg.1,dp])
  have th:pp 2≤ν:=frozen (by linarith only [third,dp])
  have νp:0≤ν:=(exp_pos _).le.trans cold
  have ν1:ν≤1:=by linarith only [A.small,d.2]
  have qs:f.s*ν≤f.s:=by simpa using mul_le_mul_of_nonneg_left ν1 sp
  have lam:=axis f w;rw [tz,rt] at lam
  have ee:=vertical f w;rw [tz,rt] at ee
  have zp:0≤z:=by change 0≤tilt f p;linarith only [rg.1,dp]
  have win:w.lam∈Icc (-(1/1000):ℝ) (1/1000):=by change z∈Icc _ _ at rg;constructor <;> linarith only [lam,rg.1,rg.2,(abs_le.mp mark).1,(abs_le.mp mark).2,d.2,dp]
  have E:w.E∈Icc (-(1/1000):ℝ) (1/1000):=by
    change z∈Icc _ _ at rg
    constructor <;> nlinarith only [ee,mul_nonneg az.le zp,mul_le_mul_of_nonneg_right ar.2 zp,mul_le_mul_of_nonneg_left (abs_le.mp mark).1 dp.le,mul_le_mul_of_nonneg_left (abs_le.mp mark).2 dp.le,mul_le_mul_of_nonneg_right d.2 dp.le,rg.2,dp,d.2]
  have wt:w.h∈Icc (0:ℝ) (3/10):=⟨by linarith only [wh,hi,pr.1,dp],by linarith only [wh,top,pr.2,qs,A.leak.2,d.2]⟩
  have no:exp (-B/1000)≤ν:=(exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left d.2 A.positive.le,A.positive])).trans cold
  have small:ν≤Reset.ε₀:=by dsimp only [Reset.ε₀];linarith only [A.small,d.2]
  have r:=AdjustableReset.four (w:=w) A.coeff A.positive.le no A.band A.theta small ⟨dp.le,by linarith only [d.2]⟩ A.leak (by simpa only [neg_div] using E) wt (by simpa only [neg_div] using win) ⟨ff,by change pp 1∈_;rw [dose];exact qa,th⟩
  have en:=r.energy;change |tilt f q-tilt f w+(f.k-5/4)*f.δ|≤16*ν*f.δ at en;rw [tz] at en
  have zl:Z≤z:=by nlinarith only [lo,mul_nonneg dp.le (by linarith only [zr.1,dp]:0≤Z)]
  have zu:z≤Z+f.δ/1000:=by nlinarith only [up,mul_le_mul_of_nonneg_left zr.2 dp.le,mul_le_mul_of_nonneg_right d.2 dp.le,dp]
  have height:q.h-w.h∈Icc 0 (2*f.s):=r.height
  have noise:ν≤1/100000:=by linarith only [A.small,d.2]
  have bal:=r.balance;change |q.lam-(w.lam+1-pp 1-f.θ)|≤12*Reset.ε₀ at bal;rw [dose,A.theta] at bal
  have em:=AdjustableReset.motion B f w 4 ⟨by linarith only [A.band.1],by linarith only [A.band.2]⟩ dp.le sp
  change w.E-4*(4:ℝ)*f.δ≤q.E ∧ q.E≤w.E+4*f.δ ∧ _ at em
  refine ⟨?_,?_,⟨by linarith only [pr.1,wh,height.1],by nlinarith only [pr.2,wh,height.2,qs]⟩,?_,?_,?_⟩
  · nlinarith only [(abs_le.mp en).1,zl,mul_le_mul_of_nonneg_right pitch.2 dp.le,mul_le_mul_of_nonneg_right noise dp.le,dp]
  · nlinarith only [(abs_le.mp en).2,zu,mul_le_mul_of_nonneg_right pitch.1 dp.le,mul_le_mul_of_nonneg_right noise dp.le,dp]
  · intro boundary;have val:q₂=18/100:=by dsimp only [q₂,knob];rw [boundary];norm_num
    rw [val] at bal;dsimp only [Reset.ε₀] at bal;change _≤q.lam+q.E
    linarith only [(abs_le.mp bal).1,win.1,em.1,E.1,d.2]
  · intro boundary;have val:q₂=32/100:=by dsimp only [q₂,knob];rw [boundary];norm_num
    rw [val] at bal;dsimp only [Reset.ε₀] at bal;change q.lam+q.E≤_
    linarith only [(abs_le.mp bal).2,win.2,em.2.1,E.2,d.2]
  · intro t lt
    interval_cases t
    · exact ⟨1,by change f.δ/100≤pp 1;linarith only [dose,qa.1,d.2]⟩
    · exact ⟨0,by linarith only [r.first₁.1,noise,d.2]⟩
    · exact ⟨1,by linarith only [r.middle.2.1,noise,d.2]⟩
    · exact ⟨0,by linarith only [r.first₃.1,noise,d.2]⟩
end LogisticUniformCollision.HighBox
