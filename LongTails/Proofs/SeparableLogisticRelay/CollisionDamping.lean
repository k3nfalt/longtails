import LongTails.Proofs.SeparableLogisticRelay.CollisionReturn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LogisticUniformCollision
namespace Damping
lemma sigmoid_bounds {p:ℝ} (h:p≤0):Real.exp p/2≤Real.sigmoid p ∧ Real.sigmoid p≤Real.exp p:=by
  have pos:=Real.exp_pos p;have up:=Real.exp_le_one_iff.mpr h
  rw [Real.sigmoid_def,Real.exp_neg]
  have d:0<1+(Real.exp p)⁻¹:=by positivity
  constructor
  · rw [←one_div (1+(Real.exp p)⁻¹),le_div_iff₀ d];field_simp;linarith only [up]
  · rw [←one_div (1+(Real.exp p)⁻¹),div_le_iff₀ d];field_simp;linarith only [pos]
lemma scalar_max {B p u:ℝ} (b:0<B) (s:0<u) (h:p≤0):
    p-B*u*Real.sigmoid p≤ -Real.log B+Real.log (2/u)-1:=by
  have pp:0<B*u/2:=by positivity
  have ha:=Real.add_one_le_exp (p+Real.log (B*u/2))
  rw [Real.exp_add,Real.exp_log pp] at ha
  have e:=mul_le_mul_of_nonneg_left (sigmoid_bounds h).1 (mul_pos b s).le
  rw [Real.log_div (mul_pos b s).ne' (by norm_num),Real.log_mul b.ne' s.ne'] at ha
  rw [Real.log_div (by norm_num) s.ne']
  nlinarith only [ha,e]
lemma noAmplify {B X Y Z X' Z' A C d z noise:ℝ} (bp:10^30≤B) (bb:Real.log B≥150)
    (x0:X≤0) (y0:Y≤0) (d0:d∈Set.Icc (0:ℝ) 1) (z0:(1/2:ℝ)≤z)
    (ac:A≤1/4 ∧ C≤1/4) (ne:0≤noise ∧ noise≤1/4)
    (ym:|Y-(Z+B*d*Real.sigmoid X)|≤noise)
    (nx:|X'-(X+A-B*Real.sigmoid X+B*d*Real.sigmoid Y)|≤noise)
    (nz:|Z'-(Y+C-B*z*Real.sigmoid Y)|≤2*noise)
    (xp:X≤ -Real.log B+2) (zp:Z≤ -Real.log B+2)
    (sep:Z+d*X≤ -3*Real.log B-30):
    X'≤ -Real.log B+2 ∧ Z'≤ -Real.log B+2 ∧ B*Real.sigmoid X≤8 ∧ B*Real.sigmoid Y≤2^20 :=by
  have b:0<B:=by linarith only [bp]
  have bq (p g:ℝ) (p0:p≤0) (pg:p≤ -Real.log B+g): B*Real.sigmoid p≤Real.exp g:=by
    have m:=mul_le_mul_of_nonneg_left (sigmoid_bounds p0).2 b.le
    have s:=Real.exp_le_exp.mpr (show Real.log B+p≤g by linarith only [pg])
    rw [Real.exp_add,Real.exp_log b] at s
    exact m.trans s
  have e2:Real.exp 2<8:=by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1,
      mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_d9]
  have ex:=bq X 2 x0 xp
  have sx:=Real.sigmoid_pos X
  have sy:=Real.sigmoid_pos Y
  have yx:=mul_le_mul_of_nonneg_right d0.2 (mul_pos b sx).le
  have xy: Y≤ -Real.log B+11:=by nlinarith only [(abs_le.mp ym).2,zp,yx,ex,e2,ne.2]
  have ey:=bq Y 11 y0 xy
  have eb:Real.exp 11≤2^20:=by
    have q:=Real.exp_one_lt_d9
    have q1:=pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤3 by linarith only [q]) 11
    rw [show (11:ℝ)=(11:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [q1]
  have Zcap:=scalar_max b (show 0<z by linarith only [z0]) y0
  have lz:Real.log (2/z)≤2:=by
    have h:2/z≤4:=(div_le_iff₀ (by linarith only [z0])).mpr (by linarith only [z0])
    have q:=Real.log_le_log (by positivity) h
    have ln4:Real.log 4≤2:=by
      rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact q.trans ln4
  refine ⟨?_,by nlinarith only [Zcap,lz,(abs_le.mp nz).2,ac.2,ne.2],ex.trans e2.le,ey.trans eb⟩
  have bd:=mul_le_mul_of_nonneg_right d0.2 (mul_pos b sy).le
  by_cases deep: X< -Real.log B-2^20
  · nlinarith only [deep,bd,ey,eb,(abs_le.mp nx).2,mul_pos b sx,ac.1,ne.2]
  · by_cases left:X< -(3/2)*Real.log B
    · have dx: d*X≤0:=mul_nonpos_of_nonneg_of_nonpos d0.1 x0
      have ee:=bq X (-(Real.log B)/2) x0 (by linarith only [left])
      have v:Real.exp (-(Real.log B)/2)≤1:=Real.exp_le_one_iff.mpr (by linarith only [bb])
      have yz:Y≤ -Real.log B+4:=by nlinarith only [(abs_le.mp ym).2,zp,yx,ee,v,ne.2]
      have red:=bq Y 4 y0 yz
      have e4:Real.exp 4≤64:=by rw [show (4:ℝ)=2+2 by norm_num,Real.exp_add];have q:=mul_self_le_mul_self (Real.exp_pos 2).le e2.le;nlinarith only [q]
      nlinarith only [left,bb,bd,red,e4,ac.1,ne.2,(abs_le.mp nx).2,mul_pos b sx]
    · have h:-(3/2)*Real.log B≤d*X := (le_of_not_gt left).trans (by nlinarith only [mul_le_mul_of_nonpos_right d0.2 x0])
      have yz:Y≤ -Real.log B:=by nlinarith only [sep,h,(abs_le.mp ym).2,yx,ex,e2,ne.2,bb]
      have red:=bq Y 0 y0 (by simpa using yz)
      rw [Real.exp_zero] at red
      have cap:=scalar_max b zero_lt_one x0
      norm_num only [div_one,mul_one] at cap
      have l2:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      nlinarith only [cap,l2,red,bd,ac.1,ne.2,(abs_le.mp nx).2]
end Damping
end LogisticUniformCollision
