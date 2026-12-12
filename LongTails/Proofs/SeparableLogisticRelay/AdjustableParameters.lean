import LongTails.Proofs.SeparableLogisticRelay.AdjustableGeometry
import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced
import LongTails.Proofs.SeparableLogisticRelay.AdjustableWord
import LongTails.Proofs.SeparableLogisticRelay.AdjustableTune
import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
import LongTails.Proofs.SeparableLogisticRelay.AdjustableBurn
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
namespace LogisticUniformCollision.Adjustable
open Real Set Replay LongTails.Proofs.SeparableLogisticMixedRows
lemma body {c k δ:ℝ} (kr:k∈Icc (5/4:ℝ) (13/10)) (dp:0<δ) (du:δ≤1/1000) (room:100≤c*δ):
    let f:=axes c k δ
    Coeff f ∧ 1/c≤f.s ∧ f.s≤50/c ∧ f.s≤δ ∧ |f.K|≤4 ∧
      ∀i j, |gram (Param.lift f) i j|≤1:=by
  intro f
  have cp:0<c:=pos_of_mul_pos_left (by linarith only [room] : 0<c*δ) dp.le
  have large:100000≤c:=by nlinarith only [room,mul_le_mul_of_nonneg_left du cp.le]
  have low:2/δ≤c/2:=(div_le_iff₀ dp).mpr (by nlinarith only [room])
  have dn:0<c-2/δ:=by linarith only [cp,low]
  have ax:f.a∈Icc (99/100:ℝ) 1:=by change _≤1-δ ∧ 1-δ≤_;constructor <;> linarith only [dp,du]
  have bx:f.b∈Icc (74/100:ℝ) (76/100):=by change _≤3/4+k*δ ∧ 3/4+k*δ≤_;constructor <;> nlinarith only [mul_nonneg (by linarith only [kr.1]:0≤k) dp.le,mul_le_mul kr.2 du dp.le (by norm_num)]
  have K:f.K∈Icc (3:ℝ) 4:=by change _≤3/4+2*k ∧ 3/4+2*k≤_;constructor <;> linarith only [kr.1,kr.2]
  have num:1≤1+3/4+2*k:=by linarith only [kr.1]
  have lim:1+3/4+2*k≤5:=by linarith only [kr.2]
  have su:f.s≤50/c:=by
    change _/(c-2/δ)≤50/c
    rw [div_le_div_iff₀ dn cp]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by linarith only [num]) lim) cp.le,low,cp]
  have sl:1/c≤f.s:=by
    change 1/c≤_/(c-2/δ)
    rw [div_le_div_iff₀ cp dn]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_self_le_mul_self zero_le_one num) cp.le,div_pos (by norm_num : (0:ℝ)<2) dp]
  have sd:f.s≤δ:=su.trans ((div_le_iff₀ cp).mpr (by nlinarith only [room]))
  let G:=Param.lift f
  have hm:0≤G.m:=by change 0≤1-f.a^2;nlinarith only [mul_self_le_mul_self (by linarith only [ax.1]) ax.2]
  have ms:G.m≤2*δ:=by change 1-(1-δ)^2≤2*δ;nlinarith only [sq_nonneg δ]
  have k2:k^2≤2:=by nlinarith only [mul_self_le_mul_self (by linarith only [kr.1]) kr.2]
  have hz:G.z≤1:=by change f.b^2+k^2*G.m+f.s≤1;nlinarith only [mul_self_le_mul_self (by linarith only [bx.1]) bx.2,mul_le_mul k2 ms hm (by norm_num),sd,du]
  have sp:0≤G.s:= (show 0≤1/c by positivity).trans sl
  have norm (i:Fin 3):‖row G i‖≤1:=by
    have z:‖row G i‖^2=gram G i i:=by rw [← real_inner_self_eq_norm_sq,row_gram G hm sp]
    have gi:gram G i i≤1:=by fin_cases i <;> first | exact hz | exact le_rfl
    nlinarith only [z,gi,sq_nonneg (‖row G i‖-1)]
  refine ⟨⟨ax,bx,⟨by linarith only [K.1],by linarith only [K.2]⟩⟩,sl,su,sd,abs_le.mpr ⟨by linarith only [K.1],K.2⟩,fun i j=>?_⟩
  change |gram G i j|≤1;rw [←row_gram G hm sp]
  exact (abs_real_inner_le_norm ..).trans ((mul_le_mul (norm i) (norm j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
end LogisticUniformCollision.Adjustable
