import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
namespace LogisticUniformCollision.HighPulse
open Replay HighWarm Real Set
lemma pair_tilt (f:Frame) (w:State):w.first+f.a*w.second f=(1+f.a)*tilt f w:=by dsimp only [State.first,State.second,tilt,Frame.a];ring
lemma active_read {B δ z:ℝ} (bp:0<B) (_dp:0<δ) (small:δ≤1/1000)
    (cold:exp (-(B*(δ/1000)))<δ/500)
    (act:sigmoid (-(B*z))∈Icc (δ/500) (δ/2)):z∈Icc 0 (δ/1000):=by
  constructor
  · by_contra! n
    have e:=Real.sigmoid_monotone (show 0≤ -(B*z) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le n.le])
    rw [sigmoid_zero] at e;linarith only [e,act.2,small]
  · by_contra! n
    have e:=Replay.binary (y:=(0:ℝ)) bp.le (Or.inl ⟨rfl,n.le⟩)
    linarith only [(abs_le.mp e).2,act.1,cold]
lemma straddle {f:Frame} {w:State} (k:f.k=129/100) (θ:f.θ=3/4) (d:f.δ∈Ioc (0:ℝ) (1/10^6))
    (Z:tilt f w∈Icc (2*f.δ/100) (16*f.δ/100)) (h:10*f.δ≤w.h)
    (mark:(w.first∈Icc 0 (f.δ/1000)) ∨ (w.second f∈Icc 0 (f.δ/1000))):
    ((w.first∈Icc 0 (f.δ/1000) → w.second f∈Icc (f.δ/50) (4*f.δ/10)) ∧
     (w.second f∈Icc 0 (f.δ/1000) → w.first∈Icc (f.δ/50) (4*f.δ/10))) ∧ f.δ≤w.third f:=by
  have a:f.a∈Icc (99/100:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith only [d.1,d.2]
  have p:0≤f.a:=by linarith only [a.1]
  have zn:0≤tilt f w:=by linarith only [d.1,Z.1]
  have eq:=pair_tilt f w
  have half: w.first∈Icc 0 (f.δ/1000) → w.second f∈Icc (f.δ/50) (4*f.δ/10):=by
    intro A
    constructor
    · by_contra! n
      nlinarith only [eq,Z.1,A.2,mul_le_mul_of_nonneg_left n.le p,mul_le_mul_of_nonneg_right a.1 zn,mul_le_mul_of_nonneg_right a.2 d.1.le,d.1]
    · by_contra! n
      nlinarith only [eq,Z.2,A.1,mul_le_mul_of_nonneg_left n.le p,mul_le_mul_of_nonneg_right a.2 zn,mul_le_mul_of_nonneg_right a.1 d.1.le,d.1]
  have other:w.second f∈Icc 0 (f.δ/1000) → w.first∈Icc (f.δ/50) (4*f.δ/10):=by
    intro A
    constructor <;> nlinarith only [eq,Z.1,Z.2,mul_le_mul_of_nonneg_right a.1 zn,mul_le_mul_of_nonneg_right a.2 zn,mul_le_mul_of_nonneg_left A.2 p,mul_le_mul_of_nonneg_right a.2 d.1.le,mul_nonneg p A.1,d.1]
  have second:w.second f∈Icc 0 (4*f.δ/10):=by
    rcases mark with u|u
    · exact ⟨by linarith only [(half u).1,d.1],(half u).2⟩
    · exact ⟨u.1,by linarith only [u.2,d.1]⟩
  have l:=axis f w;have e:=vertical f w
  have chk:0≤f.b ∧ f.b≤1:=by change 0≤f.θ+f.k*f.δ ∧ f.θ+f.k*f.δ≤1;rw [θ,k];constructor <;> linarith only [d.1,d.2]
  have scale:f.K=333/100:=by dsimp only [Frame.K];rw [θ,k];norm_num
  have el:w.E≤f.δ:=by nlinarith only [e,mul_le_mul_of_nonneg_right a.2 zn,Z.2,mul_le_mul_of_nonneg_left second.2 d.1.le,mul_le_mul_of_nonneg_left d.2 d.1.le,d.1]
  have la:w.lam≤f.δ:=by linarith only [l,second.1,Z.2,d.1]
  refine ⟨⟨half,other⟩,?_⟩
  dsimp only [State.third];rw [scale]
  nlinarith only [h,el,mul_le_mul_of_nonneg_left la chk.1,mul_le_mul_of_nonneg_right chk.2 d.1.le,d.1]
end LogisticUniformCollision.HighPulse
