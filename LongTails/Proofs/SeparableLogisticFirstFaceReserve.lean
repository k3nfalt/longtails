import LongTails.Proofs.SeparableLogisticFirstFacePrice

namespace LongTails.Proofs.SeparableLogisticFirstFaceReserve

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma support_credit (x y w : E) {α β l b ξ κ P : ℝ} (ap : 1/2≤α) (bp : 1/2≤β)
    (ab : α+β≤2) (lp : 8≤l) (bad : 0≤b) (tol : 0≤ξ)
    (sx : 0≤⟪x+y,x⟫) (sy : 0≤⟪x+y,y⟫)
    (xy : ‖x+y‖^2≤2-2*b+2*κ) (left : ⟪w,x⟫≤ξ+b) (right : ⟪w,y⟫≤ξ+b)
    (other : ‖w-(α • x+β • y)‖^2≤P) :
    ‖w+l • (x+y)‖^2+l^2*b≤P+2*(l^2-1/4)+(2*l^2-1/2)*κ+(4+4*l)*ξ := by
  have pp:=SeparableLogisticFirstFaceBoundary.pair x y ap bp sx sy
  rw [norm_sub_sq_real,inner_add_right,real_inner_smul_right,real_inner_smul_right] at other
  have non : 0≤ξ+b := add_nonneg tol bad
  have debit:=calc
    α*⟪w,x⟫+β*⟪w,y⟫≤α*(ξ+b)+β*(ξ+b) :=
      add_le_add (mul_le_mul_of_nonneg_left left (by linarith only [ap])) (mul_le_mul_of_nonneg_left right (by linarith only [bp]))
    _ ≤ 2*(ξ+b) := by rw [←add_mul];exact mul_le_mul_of_nonneg_right ab non
  have lc : 0≤l^2-1/4 := by nlinarith only [lp,sq_nonneg (l-8)]
  have gain:=mul_le_mul_of_nonneg_left xy lc
  have lpos : 0≤l := by linarith only [lp]
  have excess:=mul_nonneg bad (show 0≤l^2-1/2-4*l-4 by nlinarith only [lp,sq_nonneg (l-8)])
  have touch:=mul_le_mul_of_nonneg_left (add_le_add left right) lpos
  rw [norm_add_sq_real,real_inner_smul_right,inner_add_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg lpos]
  nlinarith only [debit,other,pp,gain,excess,touch]

lemma credit {n k l c C τ b V S : ℝ}
    (np : 2≤n) (lp : n/4≤l) (ln : l≤n) (kp : k^2≤n^2)
    (cp : 1≤c) (cu : c≤4) (init : n/2≤S) (tp : 0≤τ) (bad : 0≤b)
    (critical : (n/2+2*l)^2=C*((k^2-2)/4+2*l^2)) (support : (S+2*l)^2≤c*V)
    (debit : V+l^2*b≤k^2/4+(n+1)*τ+2*(l^2-1/4)+(2*l^2-1/2)*τ+(4+4*l)*τ) :
    b≤1000*(max 0 (c-C)+τ) := by
  let P:=(k^2-2)/4+2*l^2
  let d:=max 0 (c-C)
  have nn : 0<n := by linarith only [np]
  have lz : 0≤l := by linarith only [lp,np]
  have kk := mul_self_le_mul_self lz ln
  have pl : P≤3*n^2 := by dsimp only [P];nlinarith only [kp,kk,sq_nonneg n]
  have pp : 0≤P := by dsimp only [P];nlinarith only [sq_nonneg k,pow_le_pow_left₀ (by linarith only [np] : (0:ℝ)≤n/4) lp 2,
    mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) np]
  have gap : c-C≤d := le_max_right _ _
  have dn : 0≤d := le_max_left _ _
  have coeff : n+1+(2*l^2-1/2)+(4+4*l)≤10*n^2 := by
    nlinarith only [np,ln,kk,mul_le_mul_of_nonneg_right np nn.le]
  have bill : V+l^2*b≤P+10*n^2*τ := by
    dsimp only [P];nlinarith only [debit,mul_le_mul_of_nonneg_right coeff tp]
  have pay : C*P≤c*V := by
    change C*((k^2-2)/4+2*l^2)≤_
    rw [←critical]
    exact (pow_le_pow_left₀ (by linarith only [np,lz]) (show n/2+2*l≤S+2*l by linarith only [init]) 2).trans support
  have tilt := mul_le_mul_of_nonneg_right gap pp
  have cap := mul_le_mul_of_nonneg_left pl dn
  have eff := mul_le_mul_of_nonneg_right cu (show 0≤10*n^2*τ by positivity)
  have ch := mul_le_mul_of_nonneg_left bill (show 0≤c by linarith only [cp])
  have sqbound := pow_le_pow_left₀ (by positivity : 0≤n/4) lp 2
  have pull := mul_le_mul_of_nonneg_right sqbound bad
  have cost := mul_le_mul_of_nonneg_right cp (mul_nonneg (sq_nonneg l) bad)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos nn)).mp
  nlinarith only [pay,tilt,cap,eff,ch,pull,cost,mul_nonneg dn (sq_nonneg n),mul_nonneg tp (sq_nonneg n)]

end LongTails.Proofs.SeparableLogisticFirstFaceReserve
