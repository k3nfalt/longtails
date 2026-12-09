import LongTails.Proofs.SeparableLogisticRelay.AdjustableTune
import LongTails.Proofs.SeparableLogisticRelay.CollisionGeometry
namespace LogisticUniformCollision.Adjustable
open Param LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD Real Set
lemma data {p:Params} (n:(p.n:ℕ)=3) {c k δ g:ℝ} (big:100≤c*δ) (dp:0<δ) (du:δ≤1/1000)
    (kr:k∈Icc (5/4:ℝ) (13/10)) (rp:0<p.R) (gp:0<g) (rg:p.R*g=p.γ) (cg:c*g^2=1):
    let f:=axes c k δ
    let G:=lift f
    let D:=SeparableLogisticMixedData.observations n G
    0≤G.m ∧ 0<G.s ∧ G.z≤1 ∧ margin D=p.γ ∧ radius D=p.R:=by
  intro f G D
  have cp:0<c:=pos_of_mul_pos_left (by linarith only [big]:0<c*δ) dp.le
  have large:100000≤c:=by nlinarith only [big,mul_le_mul_of_nonneg_left du cp.le]
  have room:2/δ≤c/2:=(div_le_iff₀ dp).mpr (by nlinarith only [big])
  have den:0<c-2/δ:=by linarith only [room,cp]
  have y:0<1+3/4+2*k:=by linarith only [kr.1]
  have lim:1+3/4+2*k≤5:=by linarith only [kr.2]
  have sp:0<f.s:=div_pos (sq_pos_of_pos y) den
  have small:f.s≤1/1000:=(div_le_iff₀ den).mpr (by nlinarith only [mul_self_le_mul_self y.le lim,room,large])
  have a:f.a∈Ico (0:ℝ) 1:=by change 0≤1-δ ∧ 1-δ<1;constructor <;> linarith only [du,dp]
  have b:f.b∈Icc (3/4:ℝ) (4/5):=by
    change _≤3/4+k*δ ∧ 3/4+k*δ≤_
    constructor <;> nlinarith only [mul_nonneg (by linarith only [kr.1] : 0≤k) dp.le,mul_le_mul kr.2 du dp.le (by norm_num)]
  have m:0≤G.m:=by change 0≤1-f.a^2;nlinarith only [mul_self_le_mul_self a.1 a.2.le]
  have ms:G.m≤2*δ:=by change 1-(1-δ)^2≤2*δ;nlinarith only [sq_nonneg δ]
  have k2:k^2≤2:=by nlinarith only [mul_self_le_mul_self (by linarith only [kr.1] : 0≤k) kr.2]
  have kz:=mul_le_mul k2 ms m (by norm_num : (0:ℝ)≤2)
  have z:G.z≤1:=by
    change f.b^2+k^2*G.m+f.s≤1
    nlinarith only [mul_self_le_mul_self (by linarith only [b.1] :0≤f.b) b.2,kz,small,du]
  have one:1-f.a=δ:=by change 1-(1-δ)=δ;ring
  have num:1+f.b+f.k*(1+f.a)=1+3/4+2*k:=by change 1+(3/4+k*δ)+k*(1+(1-δ))= _;ring
  have dist:2/(1-f.a)+(1+f.b+f.k*(1+f.a))^2/f.s=c:=by
    rw [one,num];change 2/δ+(1+3/4+2*k)^2/((1+3/4+2*k)^2/(c-2/δ))=c
    let P:ℝ:=(1+3/4+2*k)^2
    have pp:0<P:=sq_pos_of_pos y
    change 2/δ+P/(P/(c-2/δ))=c
    rw [div_div_eq_mul_div];field_simp [dp.ne',pp.ne'];ring
  exact ⟨m,sp,z,SeparableLogisticMixedData.exact_data n G a (by change 0≤f.b;linarith only [b.1]) (by change 0≤k;linarith only [kr.1]) m sp z gp rp rg (dist ▸ cg)⟩
end LogisticUniformCollision.Adjustable
