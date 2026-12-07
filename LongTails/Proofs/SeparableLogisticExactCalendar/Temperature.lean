import LongTails.Proofs.SeparableLogisticExactCalendar.Execution
open Real
namespace LongTails.Proofs.SeparableLogisticExactCalendar
lemma tariff {n r:ℕ}{δ c B:ℝ}(r2:2≤(r:ℝ))(rn:(r:ℝ)≤n)(cc:64≤c)(space:3*(r:ℝ)-1≤c)
    (dp:0<δ)(du:δ≤1)(hot:4*c*log (64*(n:ℝ)*c^2/δ)/δ≤B):
    Gates r (1/c) (2*r/c) ((n:ℝ)/(2*c)) B (1/c) δ (1/(128*c)):=by
  let W:=64*(n:ℝ)*c^2/δ
  have cp:0<c:=by linarith only [cc]
  have np:0<(n:ℝ):=by linarith only [r2,rn]
  have c2:1≤c^2:=one_le_pow₀ (by linarith only [cc])
  have n1:1≤(n:ℝ):=by linarith only [r2,rn]
  have W2:2/δ≤W:=by
    apply div_le_div_of_nonneg_right _ dp.le;nlinarith only [mul_le_mul_of_nonneg_left c2 np.le,n1]
  have W1:1<W:=lt_of_lt_of_le ((lt_div_iff₀ dp).mpr (by linarith only [du])) W2
  have Lp:0<log W:=log_pos W1
  have bp:0<B:=(div_pos (mul_pos (by positivity) Lp) dp).trans_le hot
  have bill:4*c*log W≤B*δ:=(div_le_iff₀ dp).mp hot
  have low:log W≤B*(1/c)*δ/2:=by
    rw [show B*(1/c)*δ/2=(B*δ)/(2*c) by ring,le_div_iff₀ (by positivity)]
    nlinarith only [bill,mul_nonneg cp.le Lp.le]
  have low':log W≤B*((n:ℝ)/(2*c)):=by
    apply low.trans
    rw [show B*(1/c)*δ/2=B*(δ/(2*c)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (du.trans n1) (by positivity)) bp.le
  let e:=δ/(64*(n:ℝ)*c^2)
  have ep:0<e:=by dsimp only [e];positivity
  have below {a:ℝ}(h:log W≤a):exp (-a)≤e:=by
    calc exp (-a) ≤ exp (-log W):=exp_le_exp.mpr (neg_le_neg h)
         _ = e:=by rw [exp_neg,exp_log (zero_lt_one.trans W1)];dsimp only [e,W];field_simp
  have pair:e≤1/c*(1/c)*δ/2:=by
    rw [show 1/c*(1/c)*δ/2=δ/(2*c^2) by ring]
    exact div_le_div_of_nonneg_left dp.le (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right n1 (sq_nonneg c),sq_nonneg c])
  have re:(r:ℝ)*e≤δ/4:=by
    dsimp only [e]
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 np.le) dp.le,mul_le_mul_of_nonneg_right rn dp.le,mul_nonneg np.le dp.le]
  have e8:e≤1/8:=by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [du,mul_le_mul_of_nonneg_left c2 np.le,n1]
  have s1:2*(r:ℝ)/c≤1:=(div_le_one cp).mpr (by linarith only [space,r2])
  have z1:1/c≤1/2:=one_div_le_one_div_of_le (by norm_num) (by linarith only [cc])
  have m1:1/(128*c)≤1/8:=one_div_le_one_div_of_le (by norm_num) (by linarith only [cc])
  have cost:=mul_le_mul_of_nonneg_left (below low) (Nat.cast_nonneg r)
  have ghost:=mul_le_mul_of_nonneg_right s1 (exp_pos (-(B*((n:ℝ)/(2*c))))).le
  refine ⟨bp,by positivity,z1,dp,by positivity,?_,?_,?_,(below low).trans pair,?_,?_⟩
  · field_simp;nlinarith only [r2]
  · field_simp;nlinarith only [rn,r2]
  · nlinarith only [cost,ghost,(below low').trans e8,m1,re,du]
  · exact (mul_le_mul_of_nonneg_left (below low') (Nat.cast_nonneg _)).trans re
  · rw [div_le_iff₀ bp,show 1/c*δ/2*B=(B*δ)/(2*c) by ring,le_div_iff₀ (by positivity)]
    nlinarith only [bill,mul_le_mul_of_nonneg_right (log_le_log (div_pos (by norm_num) dp) W2) cp.le,mul_nonneg cp.le Lp.le]
end LongTails.Proofs.SeparableLogisticExactCalendar
