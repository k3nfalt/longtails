import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
import LongTails.Proofs.SeparableLogisticRelay.AdjustableGuard
namespace LogisticUniformCollision.Adjustable
open Real Set
lemma climb {f:Frame} {M t e B:ℝ} {m j:ℕ} (lt:j<m) (θ:f.θ=3/4) (dp:0<f.δ) (du:f.δ≤1/1000)
    (k:f.k∈Icc (5/4:ℝ) (13/10)) (sp:0≤f.s) (mp:0≤M) (bp:1000≤B) (heat:1000≤B*f.δ)
    (selected:|t-1/6|≤5/B) (small:e≤1/10) (match':(m:ℝ)+1+(1-f.k)*M-f.k/6=e):
    let w:=attained M f.k f.s f.δ t j
    w.first≤ -(f.δ/2) ∧ w.second f≤ -(f.δ/2) ∧ f.δ/2≤w.third f:=by
  intro w
  have pos:0<B:=by linarith only [bp]
  have bd:=((le_div_iff₀ pos).mp selected)
  have fund:5/B≤f.δ/100:=(div_le_iff₀ pos).mpr (by nlinarith only [heat])
  have sel:=selected.trans fund
  have tp:0≤t:=by linarith only [(abs_le.mp sel).1,du]
  have lj:|(1/8:ℝ)-(3/4)*t|≤f.δ/100:=by
    rw [show (1/8:ℝ)-3/4*t= -(3/4)*(t-1/6) by ring,abs_mul];norm_num
    nlinarith only [sel,abs_nonneg (t-1/6)]
  have raw:|w.lam|≤f.δ/100:=lj
  have diff:(j:ℝ)+1≤m:=by exact_mod_cast (show j+1≤m by omega)
  have dt:|f.k*(t-1/6)|≤1/100:=by
    rw [abs_mul,abs_of_nonneg (by linarith only [k.1] : 0≤f.k)]
    nlinarith only [mul_le_mul k.2 sel (abs_nonneg _) (by norm_num),du]
  have low:w.E≤ -(4/5)*f.δ:=by
    change f.δ*((1-f.k)*M+1-f.k*t+j)≤_
    have z:(1-f.k)*M+1-f.k*t+j≤ -(4/5):=by nlinarith only [diff,small,match',(abs_le.mp dt).1]
    nlinarith only [mul_le_mul_of_nonneg_left z dp.le]
  have hh:0≤w.h:=mul_nonneg sp (add_nonneg mp tp)
  have a:|f.a|≤1:=by change |1-f.δ|≤1;rw [abs_le];constructor <;> linarith only [dp,du]
  have b:|f.b|≤1:=by
    change |f.θ+f.k*f.δ|≤1
    rw [θ]
    rw [abs_le];constructor <;> nlinarith only [mul_le_mul k.2 du dp.le (by norm_num),mul_nonneg (by linarith only [k.1]:0≤f.k) dp.le]
  have braw:|f.b*w.lam|≤f.δ/100:=by rw [abs_mul];simpa only [one_mul] using mul_le_mul b raw (abs_nonneg _) zero_le_one
  have araw:|f.a*w.lam|≤f.δ/100:=by rw [abs_mul];simpa only [one_mul] using mul_le_mul a raw (abs_nonneg _) zero_le_one
  have K:3≤f.K:=by change 3≤f.θ+2*f.k;linarith only [θ,k.1]
  refine ⟨by change w.lam+w.E≤_;linarith only [low,(abs_le.mp raw).2,dp],by dsimp only [State.second];nlinarith only [low,(abs_le.mp araw).1,dp],?_⟩
  change _≤w.h-f.b*w.lam-f.K*w.E
  nlinarith only [hh,(abs_le.mp braw).2,mul_le_mul K (neg_le_neg low) (by linarith only [dp] : 0≤ -(-(4/5)*f.δ)) (by linarith only [K] : 0≤f.K),dp]
end LogisticUniformCollision.Adjustable
