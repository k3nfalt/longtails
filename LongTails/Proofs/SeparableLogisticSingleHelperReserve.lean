import LongTails.Proofs.SeparableLogisticSingleHelper

namespace LongTails.Proofs.SeparableLogisticSingleHelperReserve

open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma price (w V u:E) {S c g e q D:ℝ} (sp:2≤S) (gp:0<g) (cg:c*g^2=1) (near:c-9≤q)
    (hu:‖u‖=1) (wu:g*S≤⟪u,w⟫) (vu:3*g≤⟪u,V⟫) (fee:D=3+6*e-‖V‖^2) :
    S^2/6+(S/6)^2*D≤‖w‖^2+S/3*⟪w,V⟫+(S/6)^2*(q+6*e) := by
  have cp : 0<c := pos_of_mul_pos_left (by linarith only [cg] : 0<c*g^2) (sq_nonneg _)
  have iv : 1/9-q/81≤g^2 := (mul_le_mul_iff_right₀ cp).mp (by
    nlinarith only [mul_le_mul_of_nonneg_right near cp.le,sq_nonneg (c-9),cg])
  have lp : 0≤S/6 := by linarith only [sp]
  have cone:=real_inner_le_norm u (w+(S/6) • V)
  rw [hu,one_mul,inner_add_right,real_inner_smul_right] at cone
  have b : g*(S+3*(S/6))≤‖w+(S/6) • V‖ := by nlinarith only [cone,wu,mul_le_mul_of_nonneg_left vu lp]
  have sq:=pow_le_pow_left₀ (mul_nonneg gp.le (by linarith only [sp])) b 2
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg lp,real_inner_smul_right] at sq
  nlinarith only [sq,mul_le_mul_of_nonneg_right iv (sq_nonneg (S+3*(S/6))),congrArg (fun z:ℝ=>S^2*z) fee]

lemma payer {S W t τ e q D:ℝ} (s2:2≤S) (tn:0≤t) (th:0≤τ) (work:W≤S^2/6+3*τ*S)
    (reserve:S^2/6+(S/6)^2*D≤W+S/3*t+(S/6)^2*(q+6*e)) : D≤54*τ+6*t+q+6*e := by
  have sp:0<S := by linarith only [s2]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos sp)).mp
  nlinarith only [work,reserve,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 sp.le) th,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 sp.le) tn]

lemma normal {S W δ e q D:ℝ} (s2:2≤S) (dn:0≤D) (δu:δ≤1/10^6) (eu:e≤1/10^6) (qu:q≤1/10^6)
    (wn:0≤W) (reserve:S^2/6+(S/6)^2*D≤W^2+S*(4*δ)/3+(S/6)^2*(q+6*e)) :
    407*S/1000≤W := by
  have sp:0<S := by linarith only [s2]
  by_contra! fail
  have b:=mul_self_lt_mul_self wn fail
  have cs:=mul_le_mul_of_nonneg_right s2 sp.le
  nlinarith only [b,reserve,mul_nonneg (sq_nonneg (S/6)) dn,mul_le_mul_of_nonneg_right qu (sq_nonneg S),
    mul_le_mul_of_nonneg_right eu (sq_nonneg S),mul_le_mul_of_nonneg_right δu sp.le,cs,sq_pos_of_pos sp]

lemma gram (x y v:E) {e D:ℝ} (ep:0≤e) (xn:‖x‖≤1) (yn:‖y‖≤1) (vn:‖v‖≤1)
    (ρ:⟪x,y⟫≤e) (vx:⟪v,x⟫≤e) (vy:⟪v,y⟫≤e+max 0 (-⟪x,y⟫)/2)
    (fee:D=3+6*e-‖v+(x+y)‖^2) :
    0≤D ∧ max 0 (-⟪x,y⟫)≤D ∧ 1-‖v‖^2≤D ∧ 1-‖x‖^2≤D ∧ 1-‖y‖^2≤D ∧ -D≤⟪v,x⟫ ∧ -D≤⟪v,y⟫ := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_right] at fee
  have xv:=pow_le_pow_left₀ (norm_nonneg _) xn 2
  have yv:=pow_le_pow_left₀ (norm_nonneg _) yn 2
  have vv:=pow_le_pow_left₀ (norm_nonneg _) vn 2
  rcases le_total 0 (-⟪x,y⟫) with h|h
  · rw [max_eq_right h] at vy ⊢
    have bd : -⟪x,y⟫≤D := by nlinarith only [fee,xv,yv,vv,vx,vy,ep]
    refine ⟨by linarith only [bd,h],bd,?_,?_,?_,?_,?_⟩ <;> nlinarith only [fee,xv,yv,vv,vx,vy,h,ep,bd]
  · rw [max_eq_left h] at vy ⊢
    have bd : 0≤D := by nlinarith only [fee,xv,yv,vv,vx,vy,ρ,ep]
    refine ⟨bd,bd,?_,?_,?_,?_,?_⟩ <;> nlinarith only [fee,xv,yv,vv,vx,vy,h,ep,bd,ρ]

end LongTails.Proofs.SeparableLogisticSingleHelperReserve
