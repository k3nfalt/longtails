import LongTails.Proofs.SeparableLogisticFirstFaceConcentration
import LongTails.Proofs.SeparableLogisticFirstFaceEnergy

namespace LongTails.Proofs.SeparableLogisticFirstFaceRadial

open SeparableLogisticTrajectory SeparableLogisticFirstFaceConcentration SeparableLogisticFirstFaceEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cone (x y w u : E) {g S l : ℝ} (hp : 0≤S) (gp : 0≤g) (lp : 0≤l)
    (hu : ‖u‖=1) (hx : g≤⟪u,x⟫) (hy : g≤⟪u,y⟫) (hw : g*S≤⟪u,w⟫) :
    (g*(S+2*l))^2 ≤ ‖w+l • (x+y)‖^2 := by
  have d:=real_inner_le_norm u (w+l • (x+y))
  rw [hu,one_mul,inner_add_right,real_inner_smul_right,inner_add_right] at d
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [d,hw,mul_le_mul_of_nonneg_left (add_le_add hx hy) lp]

lemma radial (x y w u : E) {g n S κ : ℝ} (large : 10^6≤n) (init : n/2≤S)
    (gp : 0≤g) (hu : ‖u‖=1) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (sx : g≤⟪u,x⟫) (sy : g≤⟪u,y⟫) (sw : g*S≤⟪u,w⟫)
    (margin : -(41/10)≤n*(9*g^2-3))
    (nw : ‖w‖≤S) (dot : ⟪x,y⟫≤κ) (tol : n*κ≤1/100)
    (contact : ⟪w,x⟫+⟪w,y⟫≤1/32) :
    2*n*(S^2-‖w‖^2)≤9*S^2 ∧ 0≤⟪x+y,x⟫ ∧ 0≤⟪x+y,y⟫ := by
  have np : 0<n := by linarith only [large]
  have sp : 0<S := by linarith only [init,np]
  have sx2:=pow_le_pow_left₀ (norm_nonneg x) hx 2
  have sy2:=pow_le_pow_left₀ (norm_nonneg y) hy 2
  have q:=cone x y w u sp.le gp sp.le hu sx sy sw
  rw [norm_add_sq_real w _,norm_smul,Real.norm_eq_abs,abs_of_pos sp,real_inner_smul_right,
    inner_add_right] at q
  have contact':=mul_le_mul_of_nonneg_left contact sp.le
  have base : 9*g^2*S^2≤‖w‖^2+S^2*‖x+y‖^2+S/16 := by nlinarith only [q,contact']
  have z : ‖x+y‖^2≤2+2*κ := by rw [norm_add_sq_real];nlinarith only [sx2,sy2,dot]
  have bnd:=mul_le_mul_of_nonneg_left z (sq_nonneg S)
  have low:=mul_le_mul_of_nonneg_right margin (sq_nonneg S)
  have angle:=mul_le_mul_of_nonneg_right tol (sq_nonneg S)
  have paid:=mul_le_mul_of_nonneg_left (show 9*g^2*S^2≤‖w‖^2+(2+2*κ)*S^2+S/16
    by nlinarith only [base,bnd]) np.le
  have d:=mul_le_mul_of_nonneg_right init sp.le
  constructor
  · nlinarith only [paid,low,angle,d,sq_nonneg S]
  have strong : 5/2≤9*g^2 := by
    by_contra! below
    nlinarith only [margin,mul_lt_mul_of_pos_left below np,large]
  have zlow : 1≤‖x+y‖^2 := by
    by_contra! weak
    have st : 1<S := by linarith only [large,init]
    nlinarith only [base,mul_le_mul_of_nonneg_right strong (sq_nonneg S),
      mul_lt_mul_of_pos_left weak (sq_pos_of_pos sp),pow_le_pow_left₀ (norm_nonneg w) nw 2,
      mul_pos (sub_pos.mpr st) sp]
  rw [norm_add_sq_real] at zlow
  rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  constructor <;> nlinarith only [real_inner_comm x y,zlow,sx2,sy2,sq_nonneg ‖x‖,sq_nonneg ‖y‖]

end LongTails.Proofs.SeparableLogisticFirstFaceRadial
