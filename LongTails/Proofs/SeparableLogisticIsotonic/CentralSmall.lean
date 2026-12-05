import LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow
import LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor
import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits
import LongTails.Proofs.SeparableLogisticModerateCrossover

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralSmall

open LongTails.Algorithms.SeparableLogisticContactStep


open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution CentralUnits

lemma logarithm {T:ℕ} {n ε C h z:ℝ} (eq:z=Real.log n) (large:100000000≤z) (np:0<n)
    (ep:0<ε) (c1:1≤C) (h1:1≤h) (cprice:Real.log C≤z/100) (less:ε≤1)
    (range:-Real.log ε≤5*z) (paid:(T:ℝ)*(h*ε)≤C) :
    16*(6+Real.log ((T:ℝ)+1))≤(n-1)*C ∨ C<128 := by
  by_cases huge:128≤C
  · left
    have work:(T:ℝ)*ε≤C:=by nlinarith only [paid,mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg T) ep.le)]
    have ub:(T:ℝ)+1≤2*C/ε:=by rw [le_div_iff₀ ep];linarith only [work,less,c1,add_mul (T:ℝ) 1 ε,one_mul ε]
    have lg:=Real.log_le_log (show 0<(T:ℝ)+1 by positivity) ub
    rw [Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) (zero_lt_one.trans_le c1).ne'] at lg
    have t:Real.log ((T:ℝ)+1)≤6*z:=by linarith only [lg,cprice,range,Real.log_two_lt_d9,large]
    have k:z≤n-1:=by rw [eq];exact Real.log_le_sub_one_of_pos np
    nlinarith only [t,large,mul_le_mul k huge (by norm_num : (0:ℝ)≤128) (by linarith only [k,large] : 0≤n-1)]
  · exact Or.inr (lt_of_not_ge huge)

lemma hard {p:Params} {z y C₀:ℝ} (subprice:C₀≤(p.R/p.γ)^2) (eq:z=Real.log (p.n:ℝ)) (large:10000000000≤z)
    (floor:2147483648*z≤C₀) (price:(p.R/p.γ)^2≤2*y) (yl:z^2≤y) (yu:y≤z^4)
    (big:z^2000000≤Real.exp (z/100)) (ep:0<p.ε) (he:p.ε<Real.log 2)
    (rp:0<p.R) (yp:0<p.γ) (win:ResourceWindow.valid (p.n:ℝ) p.ε z C₀ y)
    {η:ℝ} (step:0<η) {T:ℕ} :
    let C:=(p.R/p.γ)^2
    let h:=LongTails.Algorithms.SeparableLogisticContactStep.scale (p.n:ℝ) C₀ p.ε*CentralFactor.boost z y
    η*p.R^2≤h → (T:ℝ)*(h*p.ε)*4096≤C →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro C h choice cost
  have nz:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have z1:1≤z:=by linarith only [large]
  have c128:128≤C:=by linarith only [floor,large,subprice]
  have cp:0<C:=by linarith
  have cs:C≤z^5:=by nlinarith only [price,yu,mul_nonneg (show 0≤z-2 by linarith only [large]) (pow_nonneg (zero_le_one.trans z1) 4)]
  let t:=Real.exp (z/100)
  have ct:C≤t:=cs.trans (le_monomial z1 big (by decide))
  have cl:Real.log C≤z/100:=by simpa only [t,Real.log_exp] using Real.log_le_log cp ct
  obtain ⟨_,_,uone,ucap,_⟩:=CentralFactor.factors (by linarith only [large]) yl yu
  obtain ⟨nt,nh,_,_,_,_⟩:=ResourceWindow.scales eq large floor yl yu nz ep win
  change (p.n:ℝ)=t^100 at nt
  have t1:1≤t:=by linarith only [ct,c128]
  have nHot:(p.n:ℝ)≤h:=nh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left uone (nz.trans_le nh).le)
  have h1:1≤h:=n1.trans nHot
  let g:=p.γ/p.R
  have gp:0<g:=div_pos yp rp
  have id:g^2*C=1:=by dsimp only [g,C];field_simp
  have gr:g≤1/8:=by
    apply (sq_le_sq₀ gp.le (by norm_num : (0:ℝ)≤1/8)).mp
    nlinarith only [id,mul_le_mul_of_nonneg_left c128 (sq_nonneg g)]
  have pc:C≤2*y:=price
  have yg:2≤y:=by nlinarith only [yl,large,sq_nonneg (z-2)]
  have yp':1≤y:=by linarith only [yg]
  have bC:C≤CentralFactor.boost z y:=by
    have yp5:=pow_le_pow_right₀ yp' (by decide : 1≤5)
    simp only [pow_one] at yp5
    dsimp only [CentralFactor.boost];nlinarith only [mul_le_mul yp5 (by linarith only [large] : 2≤z) (by norm_num : (0:ℝ)≤2) (pow_nonneg (zero_le_one.trans yp') 5),pc]
  have nc:(p.n:ℝ)*C≤h:=mul_le_mul nh bC cp.le (nz.trans_le nh).le
  let k:ℕ:=(p.n:ℕ)-1
  have kn:k+1=(p.n:ℕ):=by dsimp only [k];have :=p.n.pos;omega
  have repr:(k:ℝ)+1=p.n:=by exact_mod_cast kn
  have size:z≤(p.n:ℝ)-1:=eq ▸ Real.log_le_sub_one_of_pos nz
  have kp:0<k:=by exact_mod_cast (show (0:ℝ)<k by linarith only [repr,size,large])
  have strong:=cost
  have easy:(T:ℝ)*(h*p.ε)≤C:=by nlinarith only [strong,mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (zero_le_one.trans h1) ep.le)]
  have logb:=(CentralSmall.logarithm eq (by linarith only [large]) nz ep (by linarith : 1≤C) h1 cl (he.le.trans (by linarith only [Real.log_two_lt_d9])) win.2.2 easy).resolve_right c128.not_gt
  have acc:h*p.ε*(p.n:ℝ)≤1:=by
    have receipt:=win.2.1
    dsimp only [h];linarith only [receipt]
  have thousand:1024≤h:=by
    have size:z≤(p.n:ℝ)-1:=eq ▸ Real.log_le_sub_one_of_pos nz
    linarith only [size,large,nHot]
  let B:=η*p.R^2/(p.n:ℝ)
  have bp:0<B:=div_pos (mul_pos step (sq_pos_of_pos rp)) nz
  have fact:B*(p.n:ℝ)=η*p.R^2:=div_mul_cancel₀ _ nz.ne'
  have eta:B*(p.n:ℝ)/p.R^2=η:=by rw [fact];field_simp
  rw [←eta]
  apply SeparableLogisticModerateCrossover.hard kp kn gp gr rp (show p.R*g=p.γ by dsimp [g];field_simp) bp (fact.le.trans choice) ep he
  · nlinarith only [mul_le_mul_of_nonneg_right nc (sq_nonneg g),show (p.n:ℝ)*C*g^2=(p.n:ℝ) by rw [mul_assoc,mul_comm C,id,mul_one]]
  · nlinarith only [acc,mul_le_mul_of_nonneg_right thousand (mul_nonneg nz.le ep.le)]
  · have hε:h*p.ε≤1:=by nlinarith only [acc,mul_le_mul_of_nonneg_left n1 (mul_nonneg (zero_le_one.trans h1) ep.le)]
    have thin:g^2≤1/64:=by nlinarith only [pow_le_pow_left₀ gp.le gr 2]
    nlinarith only [mul_le_mul hε thin (sq_nonneg g) zero_le_one]
  · nlinarith only [mul_le_mul_of_nonneg_right strong (sq_nonneg g),id]
  · nlinarith only [mul_le_mul_of_nonneg_right logb (sq_nonneg g),show ((p.n:ℝ)-1)*C*g^2=(k:ℝ) by rw [mul_assoc,mul_comm C,id,mul_one];linarith only [repr]]


end LongTails.Proofs.SeparableLogisticIsotonic.CentralSmall
