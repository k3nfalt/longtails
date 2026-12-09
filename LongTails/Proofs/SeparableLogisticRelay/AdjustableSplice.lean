import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
import LongTails.Proofs.SeparableLogisticRelay.AdjustableGuard
namespace LogisticUniformCollision.Adjustable
open Real Set
lemma junction {f:Frame} {M t:ℝ} (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10)) (dp:0≤f.δ) (du:f.δ≤1/1000)
    (mp:0≤M) (sp:0≤f.s) (tp:t∈Icc (1/8:ℝ) (1/4)) (tap:|M*drift f-f.b/8|≤f.δ):
    let w:=mix M f.k f.s f.δ
    let q:=w.add f 0 1 t
    1/20≤w.first ∧ w.second f≤ -(1/20) ∧ w.third f=M*drift f-f.b/8 ∧
      q.first≤ -(1/2) ∧ 1/2≤q.second f ∧ 1/2≤q.third f:=by
  intro w q
  have a:f.a∈Icc (99/100:ℝ) 1:=by change _≤1-f.δ ∧ 1-f.δ≤_;constructor <;> linarith only [dp,du]
  have K:f.K∈Icc (3:ℝ) 4:=by change _≤f.θ+2*f.k ∧ f.θ+2*f.k≤_;constructor <;> linarith only [θ,kr.1,kr.2]
  have b:f.b∈Icc (3/4:ℝ) (4/5):=by
    change _≤f.θ+f.k*f.δ ∧ f.θ+f.k*f.δ≤_
    constructor <;> nlinarith only [θ,mul_nonneg (by linarith only [kr.1]:0≤f.k) dp,mul_le_mul kr.2 du dp (by norm_num)]
  have z0:0≤(f.k-1)*f.δ*M:=by positivity [sub_nonneg.mpr (show 1≤f.k by linarith only [kr.1])]
  have z:(f.k-1)*f.δ*M≤1/25:=by
    have e: M*(f.s+f.K*(f.k-1)*f.δ)-f.b/8≤f.δ:=(abs_le.mp tap).2
    nlinarith only [e,du,b.2,mul_nonneg mp sp,mul_le_mul_of_nonneg_right K.1 z0]
  have ew:w.E∈Icc (-(1/25):ℝ) 0:=by change -(1/25)≤f.δ*((1-f.k)*M) ∧ f.δ*((1-f.k)*M)≤0;constructor <;> nlinarith only [z0,z]
  have wl:w.lam=1/8:=rfl
  have qt:0≤f.k*t:=mul_nonneg (by linarith only [kr.1]) (by linarith only [tp.1])
  have qu:f.k*t≤1/2:=by nlinarith only [mul_le_mul kr.2 tp.2 (by linarith only [tp.1]) (by norm_num)]
  have eq:q.E∈Icc (-(1/25):ℝ) (1/1000):=by
    change -(1/25)≤w.E+f.δ*(1-f.k*t) ∧ w.E+f.δ*(1-f.k*t)≤1/1000
    constructor <;> nlinarith only [ew.1,ew.2,du,mul_nonneg dp qt,mul_nonneg dp (show 0≤1-f.k*t by linarith only [qu])]
  have l:q.lam≤ -(9/10):=by change w.lam+0-1-f.θ*t≤_;rw [wl,θ];linarith only [tp.1]
  have h:0≤q.h:=by change 0≤f.s*M+f.s*t;positivity [show 0≤t by linarith only [tp.1]]
  refine ⟨by change 1/20≤w.lam+w.E;linarith only [wl,ew.1],by dsimp only [State.second];rw [wl];linarith only [a.1,ew.2],?_,
    by change q.lam+q.E≤_;linarith only [l,eq.2],?_,?_⟩
  · dsimp only [w,mix,State.third,drift];ring
  · dsimp only [State.second];nlinarith only [mul_le_mul a.1 (neg_le_neg l) (by norm_num) (by linarith only [a.1] : 0≤f.a),eq.1]
  · dsimp only [State.third]
    nlinarith only [h,mul_le_mul b.1 (neg_le_neg l) (by norm_num) (by linarith only [b.1] : 0≤f.b),
      mul_le_mul_of_nonneg_left eq.2 (by linarith only [K.1] : 0≤f.K),K.2]
end LogisticUniformCollision.Adjustable
