import LongTails.Proofs.SeparableLogisticIsotonic.CalendarResources
import LongTails.Proofs.SeparableLogisticModerateCrossover
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall
noncomputable section
open CalendarNumbers LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution CentralUnits

lemma logarithm {T:ℕ} {n ε C h z:ℝ} (eq:z=Real.log n) (large:100000000≤z) (np:0<n)
    (ep:0<ε) (c1:1≤C) (h1:1≤h) (cprice:Real.log C≤z/100) (less:ε≤1)
    (range:-Real.log ε≤6*z) (paid:(T:ℝ)*(h*ε)≤C) :
    16*(6+Real.log ((T:ℝ)+1))≤(n-1)*C ∨ C<128 := by
  by_cases huge:128≤C
  · left
    have work:(T:ℝ)*ε≤C:=by nlinarith only [paid,mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg T) ep.le)]
    have ub:(T:ℝ)+1≤2*C/ε:=by rw [le_div_iff₀ ep];linarith only [work,less,c1,add_mul (T:ℝ) 1 ε,one_mul ε]
    have lg:=Real.log_le_log (show 0<(T:ℝ)+1 by positivity) ub
    rw [Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) (zero_lt_one.trans_le c1).ne'] at lg
    have t:Real.log ((T:ℝ)+1)≤7*z:=by linarith only [lg,cprice,range,Real.log_two_lt_d9,large]
    have k:z≤n-1:=by rw [eq];exact Real.log_le_sub_one_of_pos np
    nlinarith only [t,large,mul_le_mul k huge (by norm_num : (0:ℝ)≤128) (by linarith only [k,large] : 0≤n-1)]
  · exact Or.inr (lt_of_not_ge huge)

lemma fromCosts {p:Params} {C h η:ℝ} {T:ℕ} (c128:128≤C) (ex:C=(p.R/p.γ)^2)
    (step:0<η) (rp:0<p.R) (yp:0<p.γ) (ep:0<p.ε) (he:p.ε<Real.log 2)
    (two:2≤(p.n:ℕ)) (nc:(p.n:ℝ)*C≤h) (acc:h*p.ε*(p.n:ℝ)≤1) (thousand:1024≤h)
    (choice:η*p.R^2≤h) (cost:(T:ℝ)*(h*p.ε)*4096≤C)
    (logb:16*(6+Real.log ((T:ℝ)+1))≤((p.n:ℝ)-1)*C):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  have nz:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) by omega)
  have h1:1≤h:=by linarith only [thousand]
  let g:=p.γ/p.R
  have gp:0<g:=div_pos yp rp
  have id:g^2*C=1:=by dsimp only [g];rw [ex];field_simp
  have gr:g≤1/8:=by
    apply (sq_le_sq₀ gp.le (by norm_num : (0:ℝ)≤1/8)).mp
    nlinarith only [id,mul_le_mul_of_nonneg_left c128 (sq_nonneg g)]
  let k:ℕ:=(p.n:ℕ)-1
  have kn:k+1=(p.n:ℕ):=by dsimp only [k];have :=p.n.pos;omega
  have repr:(k:ℝ)+1=p.n:=by exact_mod_cast kn
  have kp:0<k:=by dsimp only [k];omega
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
  · nlinarith only [mul_le_mul_of_nonneg_right cost (sq_nonneg g),id]
  · nlinarith only [mul_le_mul_of_nonneg_right logb (sq_nonneg g),show ((p.n:ℝ)-1)*C*g^2=(k:ℝ) by rw [mul_assoc,mul_comm C,id,mul_one];linarith only [repr]]

lemma hard {p:Params} {z C v:ℝ} (X:Window (p.n:ℝ) v p.ε z) (src:v≤C) (top:C≤2*z^4) (ex:C=(p.R/p.γ)^2)
    (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ} :
    let h:=scale (p.n:ℝ) v p.ε*z^4868
    η*p.R^2≤h → (T:ℝ)*(h*p.ε)*4096≤C →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  intro h choice cost
  have ep:=X.acc
  have nz:=X.pop
  have z1:1≤z:=by linarith only [X.large]
  have c128:128≤C:=by nlinarith only [src,X.floor,X.large]
  have cp:0<C:=by linarith only [c128]
  obtain ⟨_,_,_,acc,pop,thousand⟩:=resources X
  change h*p.ε*(p.n:ℝ)≤1 at acc
  have nc:(p.n:ℝ)*C≤h:=pop C cp.le top
  change 1024≤h at thousand
  have h1:1≤h:=by linarith only [thousand]
  have cs:C≤z^5:=by nlinarith only [top,mul_nonneg (show 0≤z-2 by linarith only [X.large]) (pow_nonneg (zero_le_one.trans z1) 4)]
  have ct:=cs.trans (le_monomial z1 (explicit_threshold X.large) (by decide))
  have cl:Real.log C≤z/100:=by simpa only [Real.log_exp] using Real.log_le_log cp ct
  have easy:(T:ℝ)*(h*p.ε)≤C:=by nlinarith only [cost,mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (zero_le_one.trans h1) ep.le)]
  have logb:=(logarithm X.log (by linarith only [X.large]) nz ep (by linarith : 1≤C) h1 cl (he.le.trans (by linarith only [Real.log_two_lt_d9])) X.right easy).resolve_right c128.not_gt
  have size:z≤(p.n:ℝ)-1:=X.log ▸ Real.log_le_sub_one_of_pos nz
  have two:2≤(p.n:ℕ):=by exact_mod_cast (show (2:ℝ)≤p.n by linarith only [size,X.large])
  exact fromCosts c128 ex step rp yp ep he two nc acc thousand choice cost logb


end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall
