import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPulse
import LongTails.Proofs.SeparableLogisticBoxInverse
namespace LogisticUniformCollision.HighBox
open Real Set Replay AdjustableReset HighWarm LongTails.Proofs.SeparableLogisticBoxInverse
lemma inverse {B q:ℝ} (bp:0<B) (qp:q∈Ioo (0:ℝ) 1):sigmoid (-(B*(odds q/B)))=q:=by
  rw [show B*(odds q/B)=odds q by field_simp,Real.sigmoid_def,neg_neg,odds,
    Real.exp_log (div_pos (sub_pos.mpr qp.2) qp.1)]
  rw [show 1+(1-q)/q=1/q by field_simp [qp.1.ne'];ring]
  simp
noncomputable def clampSecond (f:Frame) (Z h z:ℝ):State:=⟨Z-z,f.a*Z+f.δ*z,h⟩
lemma coordinates (f:Frame) (Z h z:ℝ):
    (clampSecond f Z h z).second f=z ∧ tilt f (clampSecond f Z h z)=Z ∧ (clampSecond f Z h z).h=h:=by
  dsimp only [clampSecond,State.second,tilt,Frame.a];exact ⟨by ring,by ring,rfl⟩
lemma recover (f:Frame) (w:State):clampSecond f (tilt f w) w.h (w.second f)=w:=by
  cases w;dsimp only [clampSecond,tilt,State.second,Frame.a];congr 1 <;> ring
noncomputable def entry (B:ℝ) (f:Frame) (Z h q:ℝ):=clampSecond f Z h (odds q/B)
lemma engagement {B:ℝ} (f:Frame) (Z h:ℝ) {q:ℝ} (bp:0<B) (qp:q∈Ioo (0:ℝ) 1):
    weights B f (entry B f Z h q) 1=q:=by
  change sigmoid (-(B*(clampSecond f Z h (odds q/B)).second f))=q
  rw [(coordinates ..).1];exact inverse bp qp
lemma odds_width {B q r ν:ℝ} (bp:0<B) (_rp:0≤r) (sel:q∈Icc ν (1-ν))
    (temp:exp (-(B*r))<ν):|odds q/B|≤r:=by
  have nz:0<ν:=lt_trans (exp_pos _) temp
  have qp:q∈Ioo (0:ℝ) 1:=⟨nz.trans_le sel.1,by linarith only [nz,sel.2]⟩
  have seen:=inverse bp qp
  rw [abs_le];constructor
  · by_contra! u;have z:=binary (t:=odds q/B) (y:=(1:ℝ)) bp.le (Or.inr ⟨rfl,u.le⟩)
    rw [seen] at z;linarith only [(abs_le.mp z).1,temp,sel.2]
  · by_contra! u;have z:=binary (t:=odds q/B) (y:=(0:ℝ)) bp.le (Or.inl ⟨rfl,u.le⟩)
    rw [seen] at z;linarith only [(abs_le.mp z).2,temp,sel.1]
lemma factors {f:Frame} (kr:f.k∈Icc (5/4:ℝ) (13/10)) (θ:f.θ=3/4)
    (d:f.δ∈Icc (0:ℝ) (1/10^6)):
    f.a∈Icc (99/100:ℝ) 1 ∧ f.b∈Icc (7/10:ℝ) 1 ∧ f.K∈Icc (3:ℝ) 4 ∧ |f.d|≤1:=by
  have a:f.a∈Icc (99/100:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith only [d.1,d.2]
  have mul:f.k*f.δ∈Icc (0:ℝ) (1/1000):=
    ⟨mul_nonneg (by linarith only [kr.1]) d.1,by nlinarith only [mul_le_mul kr.2 d.2 d.1 (by norm_num)]⟩
  refine ⟨a,?_,?_,?_⟩
  · dsimp only [Frame.b];rw [θ];constructor <;> linarith only [mul.1,mul.2]
  · dsimp only [Frame.K];rw [θ];constructor <;> linarith only [kr.1,kr.2]
  · dsimp only [Frame.d];rw [θ,abs_le];constructor <;> linarith only [a.1,a.2,mul.1,mul.2]
lemma dark {B ν Z h z:ℝ} {f:Frame} (k:f.k∈Icc (5/4:ℝ) (13/10)) (θ:f.θ=3/4) (d:f.δ∈Icc (0:ℝ) (1/10^6))
    (heat:0≤B) (cold:exp (-(B*(f.δ/4)))≤ν)
    (neg:Z∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ)) (raw:|z|≤f.δ/100) (hp:0≤h):
    let p:=clampSecond f Z h z
    1-ν≤weights B f p 0 ∧ weights B f p 2≤ν ∧ |p.lam|≤3*f.δ ∧ |p.E|≤3*f.δ:=by
  intro p
  obtain ⟨a,b,K,_⟩:=factors k θ d; have zp:=abs_le.mp raw
  have np:Z≤0:=neg.2.trans (by nlinarith only [d.1])
  have ll:p.lam∈Icc (-(3:ℝ)*f.δ) (-(7/10)*f.δ):=by
    change _≤Z-z ∧ Z-z≤_;constructor <;> linarith only [neg.1,neg.2,zp.1,zp.2,d.1]
  have ee:p.E∈Icc (-(3:ℝ)*f.δ) (-(7/10)*f.δ):=by
    change _≤f.a*Z+f.δ*z ∧ f.a*Z+f.δ*z≤_
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right a.2 (neg_nonneg.mpr np),mul_le_mul_of_nonneg_right a.1 (neg_nonneg.mpr np),
      mul_le_mul_of_nonneg_left zp.1 d.1,mul_le_mul_of_nonneg_left zp.2 d.1,mul_le_mul_of_nonneg_left d.2 d.1,neg.1,neg.2,d.1]
  have hot:p.first≤ -(f.δ/4):=by change p.lam+p.E≤_;linarith only [ll.2,ee.2,d.1]
  have quiet:f.δ/4≤p.third f:=by
    change _≤h-f.b*p.lam-f.K*p.E
    nlinarith only [mul_le_mul b.1 (neg_le_neg ll.2) (by nlinarith only [d.1]:0≤ -(-(7/10)*f.δ)) (by linarith only [b.1]:0≤f.b),
      mul_le_mul K.1 (neg_le_neg ee.2) (by nlinarith only [d.1]:0≤ -(-(7/10)*f.δ)) (by linarith only [K.1]:0≤f.K),hp,d.1]
  have A:=Replay.binary (y:=(1:ℝ)) heat (Or.inr ⟨rfl,hot⟩)
  have C:=Replay.binary (y:=(0:ℝ)) heat (Or.inl ⟨rfl,quiet⟩)
  refine ⟨?_,?_,?_,?_⟩
  · change 1-ν≤sigmoid (-(B*p.first));linarith only [(abs_le.mp (A.trans cold)).1]
  · change sigmoid (-(B*p.third f))≤ν;linarith only [(abs_le.mp (C.trans cold)).2]
  · rw [abs_le];constructor <;> linarith only [ll.1,ll.2,d.1]
  · rw [abs_le];constructor <;> linarith only [ee.1,ee.2,d.1]
end LogisticUniformCollision.HighBox
