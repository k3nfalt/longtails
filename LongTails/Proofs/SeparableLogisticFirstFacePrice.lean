import LongTails.Proofs.SeparableLogisticFirstFaceBoundary

namespace LongTails.Proofs.SeparableLogisticFirstFacePrice

lemma geometry {n c g : ℝ} (large : 10^6≤n) (cp : 0<c) (scale : c*g^2=1) :
    let k:=n-2
    let l:=(k^2-2)/(2*n)
    let C:=2+n^2/(k^2-2)
    c≤C → 2<k^2 ∧ 8≤l ∧ l≤n ∧ n^2/8≤(k^2-2)/4 ∧ c≤4 ∧ -(41/10)≤n*(9*g^2-3) := by
  intro k l C bound
  have np : 0<n := by linarith only [large]
  have n2 : 10^6*n≤n^2 := by nlinarith only [mul_le_mul_of_nonneg_right large np.le]
  have ke : k^2=n^2-4*n+4 := by dsimp only [k];ring
  have kp : 2<k^2 := by nlinarith only [n2,ke,large]
  have kd : 0<k^2-2 := sub_pos.mpr kp
  have low : n^2/8≤(k^2-2)/4 := by nlinarith only [n2,ke,large]
  have cb : n*(C-3)≤41/10 := by
    dsimp only [C]
    field_simp [kd.ne']
    nlinarith only [ke,congrArg (fun z:ℝ=>n*z) ke,n2,large]
  have price:=mul_le_mul_of_nonneg_left bound np.le
  have cut : c≤4 := by
    by_contra! more
    nlinarith only [cb,price,mul_lt_mul_of_pos_left more np,large]
  have inverse : 3-c≤9*g^2-3 := by
    apply (mul_le_mul_iff_right₀ cp).mp
    nlinarith only [scale,sq_nonneg (c-3)]
  refine ⟨kp,?_,?_,low,cut,?_⟩
  · exact (le_div_iff₀ (by positivity : 0<2*n)).mpr (by nlinarith only [ke,large,n2])
  · exact (div_le_iff₀ (by positivity : 0<2*n)).mpr (by nlinarith only [ke,large,n2])
  · nlinarith only [mul_le_mul_of_nonneg_left inverse np.le,cb,price]

lemma deficit {n k l c C τ V S : ℝ} (np : 2≤n) (lp : 8≤l) (ln : l≤n)
    (low : n^2/8≤(k^2-2)/4) (cp : 0<c) (cu : c≤4) (init : n/2≤S)
    (tp : 0<τ) (gap : 10^5*τ≤C-c)
    (critical : (n/2+2*l)^2=C*((k^2-2)/4+2*l^2)) (support : (S+2*l)^2≤c*V)
    (debit : V ≤ k^2/4+(n+1)*τ+2*(l^2-1/4)+(2*l^2-1/2)*τ+(4+4*l)*τ) : False := by
  let P:=(k^2-2)/4+2*l^2
  have npos : 0<n := by linarith only [np]
  have n2 : 2*n≤n^2 := by nlinarith only [mul_le_mul_of_nonneg_right np npos.le]
  have Ppos : 0<P := by dsimp only [P];nlinarith only [low,sq_pos_of_pos npos,sq_nonneg l]
  have coeff : n+1+(2*l^2-1/2)+(4+4*l)≤10*n^2 := by
    nlinarith only [np,n2,ln,mul_self_le_mul_self (by linarith only [lp]) ln]
  have bill : V≤P+10*n^2*τ := by dsimp only [P];nlinarith only [debit,mul_le_mul_of_nonneg_right coeff tp.le]
  have pay : C*P≤c*V := by
    change C*((k^2-2)/4+2*l^2)≤_
    rw [←critical]
    exact (pow_le_pow_left₀ (by linarith only [np,lp]) (show n/2+2*l≤S+2*l by linarith only [init]) 2).trans support
  have larger : n^2/8≤P := by dsimp only [P];nlinarith only [low,sq_nonneg l]
  have room:=mul_le_mul_of_nonneg_right gap Ppos.le
  have diff:=mul_le_mul_of_nonneg_left larger (show 0≤10^5*τ by positivity)
  have charge:=mul_le_mul_of_nonneg_left bill cp.le
  have maxCharge:=mul_le_mul_of_nonneg_right cu (show 0≤10*n^2*τ by positivity)
  nlinarith only [pay,room,diff,charge,maxCharge,mul_pos (sq_pos_of_pos npos) tp]

end LongTails.Proofs.SeparableLogisticFirstFacePrice
