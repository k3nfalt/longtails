import LongTails.Proofs.SeparableLogisticRelay.WideThermalGrowth

namespace LogisticUniformCollision.Balanced.Wide

open Real

lemma gate {B y w t z:ℝ} (bp:0<B) (yp:0≤y) (edge:width B y≤w) (room:1000*w≤B)
    (v:9*w/10≤t) (a:9*w/10≤z):
    12*w≤B*R (exp y) (-z) ∧ 4*R (exp y) t≤R (exp y) (-z):=by
  have dn:0≤excess B y:=le_max_left ..
  have d:y-log B≤excess B y:=le_max_right ..
  change 16+2*excess B y≤w at edge
  have r:16≤w:=by linarith only [edge,dn]
  have wp:0≤w:=by linarith only [r]
  have z0:0≤z:=by linarith only [a,r]
  have ev0:=exp_le_exp.mpr (show (8:ℝ)≤t by linarith only [v,r])
  have e8:64≤exp (8:ℝ):=by
    have k:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) exp_one_gt_two.le 8
    rw [←exp_nat_mul] at k;norm_num at k;linarith only [k]
  have room':24*w≤exp (z+log B-y):=by
    have k:exp (8+w*(4/10))≤exp (z+log B-y):=exp_le_exp.mpr (by linarith only [a,edge,d])
    rw [exp_add] at k
    nlinarith only [mul_le_mul e8 (add_one_le_exp (w*(4/10))) (by linarith only [wp]:0≤w*(4/10)+1) (exp_pos _).le,k,wp]
  have e':exp (z+log B-y)*(exp y*exp (-z))=B:=by
    rw [←exp_add,←exp_add,show z+log B-y+(y+ -z)=log B by ring,exp_log bp]
  have prod:=mul_le_mul_of_nonneg_right room' (mul_nonneg (exp_pos y).le (exp_pos (-z)).le)
  constructor
  · dsimp only [R];rw [mul_one_div,le_div_iff₀ (by positivity)];nlinarith only [room,prod,e',wp]
  · dsimp only [R];rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have tiny:exp (-z)≤1:=exp_le_one_iff.mpr (by linarith only [z0])
    have high:64*exp y≤exp y*exp t:=by nlinarith only [mul_le_mul_of_nonneg_left (e8.trans ev0) (exp_pos y).le]
    nlinarith only [mul_le_mul_of_nonneg_left tiny (exp_pos y).le,one_le_exp yp,high]

lemma next_width {B y Y β q:ℝ} (step:Y≤y+β*q) (cost:0≤β*q) :
    width B Y≤width B y+2*(β*q):=by
  have d:excess B Y≤excess B y+β*q:=by
    dsimp only [excess]
    apply max_le
    · linarith only [le_max_left 0 (y-log B),cost]
    · linarith only [le_max_right 0 (y-log B),step]
  dsimp only [width];linarith only [d]

lemma flip {B w Y y δ X q z θ r:ℝ} (b:0<B) (wp:16≤w) (dp:0≤δ) (tiny:δ≤1/100)
    (edge:width B y≤w) (h:0≤θ) (th:θ≤1) (cold:0≤r) (off:B*r≤1) (_q0:0≤q) (z0:0≤z)
    (E:Y≤y+(B*δ)*z):
    (X=w+B*(q-z-θ*r) → 4*q≤z → 12*w≤B*z → X≤ -(3*w+width B Y)) ∧
    (X= -w+B*(q-z-θ*r) → 4*z≤q → 12*w≤B*q → 3*w+width B Y≤X):=by
  have d:=next_width (B:=B) E (mul_nonneg (mul_nonneg b.le dp) z0)
  have f:=mul_le_mul_of_nonneg_right tiny (mul_nonneg b.le z0)
  have t:=mul_nonneg b.le (mul_nonneg h cold)
  have r':=mul_le_mul_of_nonneg_left (mul_le_of_le_one_left cold th) b.le
  constructor <;> intro eq bal gain
  · nlinarith only [d,f,t,eq,edge,gain,wp,mul_le_mul_of_nonneg_left bal b.le]
  · nlinarith only [d,f,r',eq,edge,gain,off,wp,mul_le_mul_of_nonneg_left bal b.le]

end LogisticUniformCollision.Balanced.Wide
