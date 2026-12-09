import LongTails.Proofs.SeparableLogisticRelay.CollisionExecution
import Mathlib.Analysis.SpecialFunctions.Sigmoid
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def axes (c k δ:ℝ):Frame:=⟨δ,3/4,k,(1+3/4+2*k)^2/(c-2/δ)⟩
noncomputable def pulse (c k M δ:ℝ):ℝ:=
  let f:=axes c k δ
  M*f.s+(f.K*(k-1))*(M*δ)-f.b/8
lemma signs {M c k δ:ℝ} (kp:k∈Icc (5/4:ℝ) (13/10)) (dp:0<δ) (du:δ≤1/1000) (big:100≤c*δ)
    (mp:0≤M) (height:M≤c/100000):
    (M*δ≤51/1000 → pulse c k M δ≤ -1/50) ∧ (19/100≤M*δ → 1/50≤pulse c k M δ):=by
  let f:=axes c k δ
  have cp:0<c:=pos_of_mul_pos_left (by linarith only [big] :0<c*δ) dp.le
  have low:2/δ≤c/2:=(div_le_iff₀ dp).mpr (by nlinarith only [big])
  have den:0<c-2/δ:=by linarith only [cp,low]
  have num:0≤1+3/4+2*k:=by linarith only [kp.1]
  have hi:1+3/4+2*k≤5:=by linarith only [kp.2]
  have sp:0≤f.s:=div_nonneg (sq_nonneg _) den.le
  have cap:f.s≤50/c:=by
    change _/(c-2/δ)≤50/c
    rw [div_le_div_iff₀ den cp]
    nlinarith only [mul_self_le_mul_self num hi, mul_le_mul_of_nonneg_right (mul_self_le_mul_self num hi) cp.le,low,cp]
  have init:M*f.s≤1/1000:=by
    have a:=mul_le_mul height cap sp (div_nonneg cp.le (by norm_num))
    have e:c/100000*(50/c)=1/2000:=by field_simp [cp.ne'];ring
    rw [e] at a;linarith only [a]
  have K:f.K∈Icc (3:ℝ) (7/2):=by change _≤3/4+2*k ∧ 3/4+2*k≤_;constructor <;> linarith only [kp.1,kp.2]
  have coeff:f.K*(k-1)∈Icc (3/4:ℝ) (21/20):=
    ⟨by nlinarith only [mul_le_mul K.1 (show 1/4≤k-1 by linarith only [kp.1]) (by norm_num) (by linarith only [K.1] : 0≤f.K)],
     by nlinarith only [mul_le_mul K.2 (show k-1≤3/10 by linarith only [kp.2]) (by linarith only [kp.1] : 0≤k-1) (by norm_num)]⟩
  have b:f.b∈Icc (3/4:ℝ) (4/5):=by
    change _≤3/4+k*δ ∧ 3/4+k*δ≤_
    constructor <;> nlinarith only [mul_nonneg (by linarith only [kp.1] : 0≤k) dp.le,mul_le_mul kp.2 du dp.le (by norm_num)]
  change (_ → M*f.s+(f.K*(k-1))*(M*δ)-f.b/8≤_) ∧ (_ → _≤M*f.s+(f.K*(k-1))*(M*δ)-f.b/8)
  constructor
  · intro small;nlinarith only [init,mul_le_mul coeff.2 small (mul_nonneg mp dp.le) (by norm_num),b.1]
  · intro wide;nlinarith only [mul_nonneg mp sp,mul_le_mul coeff.1 wide (by norm_num) (by linarith only [coeff.1]:0≤f.K*(k-1)),b.2]
end LogisticUniformCollision.Adjustable
