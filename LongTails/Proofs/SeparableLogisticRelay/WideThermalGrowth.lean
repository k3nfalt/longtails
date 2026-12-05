import LongTails.Proofs.SeparableLogisticRelay.ThermalCycleEnd

namespace LogisticUniformCollision.Balanced.Wide

open Real

noncomputable def excess (B y:ℝ):ℝ:=max 0 (y-log B)

noncomputable def width (B y:ℝ):ℝ:=16+2*excess B y

lemma smaller {u y a B:ℝ} (bp:0<B) (aa:0≤a) (near:log B-1≤y):
    B*R (exp y) u≤3 ∨ B*R (exp y) (-a*u)≤3:=by
  have bound (v:ℝ) (vp:0≤v):B*R (exp y) v≤3:=by
    have e:B≤3*exp y:=by
      have k:=exp_le_exp.mpr (show log B≤y+1 by linarith only [near])
      rw [exp_log bp,exp_add] at k
      nlinarith only [k,mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos y).le]
    dsimp only [R];rw [mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith only [e,mul_le_mul_of_nonneg_left (one_le_exp vp) (exp_pos y).le]
  by_cases first:0≤u
  · exact Or.inl (bound _ first)
  · exact Or.inr (bound _ (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr aa) (le_of_not_ge first)))

lemma grow {B δ x X y Y q r t z:ℝ} (bp:0<B) (dp:0≤δ) (tiny:δ≤1/100)
    (theta:0≤t) (cold:0≤r) (u:|x|≤width B y) (v:|X|≤width B Y)
    (mass:B*q≤3 ∨ B*z≤3) (step:X=x+B*(q-z-t*r)) (energy:Y≤y+δ*(B*z)):
    1+excess B Y≤(1+50*δ)*(1+excess B y):=by
  let d:=excess B y;let D:=excess B Y
  have dn:0≤d:=le_max_left ..;have en:0≤D:=le_max_left ..
  have e:y-log B≤d:=le_max_right ..
  have a:x≤16+2*d:=(abs_le.mp u).2
  have b:-(16+2*D)≤X:=(abs_le.mp v).1
  have w:B*z≤35+2*d+2*D:=by
    rcases mass with h|h
    · nlinarith only [h,step,a,b,mul_nonneg bp.le (mul_nonneg theta cold)]
    · linarith only [h,dn,en]
  by_cases pos:0≤Y-log B
  · have eq:D=Y-log B:=max_eq_right pos
    have d0:0≤δ*(35+4*d):=mul_nonneg dp (by linarith only [dn])
    have g:D-d≤δ*(35+2*d+2*D):=by nlinarith only [mul_le_mul_of_nonneg_left w dp,energy,eq,e]
    by_cases gain:0≤D-d
    · have s:=mul_le_mul_of_nonneg_right tiny gain
      change 1+D≤(1+50*δ)*(1+d)
      nlinarith only [g,s,dp,mul_nonneg dp dn]
    · change 1+D≤(1+50*δ)*(1+d);nlinarith only [le_of_not_ge gain,dp,mul_nonneg dp dn]
  · have eq:D=0:=max_eq_left (le_of_not_ge pos)
    change 1+D≤(1+50*δ)*(1+d);nlinarith only [eq,dp,dn,mul_nonneg dp dn]

lemma below {B β y q:ℝ} (_bp:0<B) (heat:0≤β) (q1:q≤1) (v:y≤log B-1)
    (small:2*β≤log B) (size:β*exp 16≤exp (log B/2))
    (weak:q≤exp 16/exp y): y+β*q≤log B:=by
  by_cases low:y≤log B-β
  · nlinarith only [mul_le_mul_of_nonneg_left q1 heat,low]
  have hy:log B/2≤y:=by linarith only [lt_of_not_ge low,small]
  have s:β*exp 16≤exp y:=size.trans (exp_le_exp.mpr hy)
  have p:β*q≤1:=by
    apply (mul_le_mul_iff_left₀ (exp_pos y)).mp
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (exp_pos y)).mp weak) heat,s]
  linarith only [p,v]

end LogisticUniformCollision.Balanced.Wide
