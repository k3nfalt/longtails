import LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor
import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits
import LongTails.Proofs.SeparableLogisticModerateCrossover

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralSmall

open LongTails.Algorithms.SeparableLogisticContactStep


open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution CentralUnits

lemma logarithm {T:ℕ} {n ε C h z:ℝ} (eq:z=Real.log n) (large:100000000≤z) (np:0<n)
    (ep:0<ε) (c1:1≤C) (h1:1≤h) (cprice:Real.log C≤z/100) (small:5*z≤2*(-Real.log ε))
    (range:2*(-Real.log ε)≤7*z) (paid:(T:ℝ)*(h*ε)≤C) :
    16*(6+Real.log ((T:ℝ)+1))≤(n-1)*C ∨ C<128 := by
  by_cases huge:128≤C
  · left
    have less:ε≤1:=by apply (Real.log_le_log_iff ep zero_lt_one).mp;rw [Real.log_one];linarith only [small,large]
    have work:(T:ℝ)*ε≤C:=by nlinarith only [paid,mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg T) ep.le)]
    have ub:(T:ℝ)+1≤2*C/ε:=by rw [le_div_iff₀ ep];linarith only [work,less,c1,add_mul (T:ℝ) 1 ε,one_mul ε]
    have lg:=Real.log_le_log (show 0<(T:ℝ)+1 by positivity) ub
    rw [Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) (zero_lt_one.trans_le c1).ne'] at lg
    have t:Real.log ((T:ℝ)+1)≤5*z:=by linarith only [lg,cprice,range,Real.log_two_lt_d9,large]
    have k:z≤n-1:=by rw [eq];exact Real.log_le_sub_one_of_pos np
    nlinarith only [t,large,mul_le_mul k huge (by norm_num : (0:ℝ)≤128) (by linarith only [k,large] : 0≤n-1)]
  · exact Or.inr (lt_of_not_ge huge)

lemma hard {p:Params} {z y C₀:ℝ} (subprice:C₀≤(p.R/p.γ)^2) (eq:z=Real.log (p.n:ℝ)) (large:100000000≤z)
    (floor:2147483648*z≤C₀) (price:(p.R/p.γ)^2≤2*y) (yl:z^2≤y) (yu:y≤z^4)
    (big:z^2000000≤Real.exp (z/100)) (ep:0<p.ε) (he:p.ε<Real.log 2)
    (rp:0<p.R) (yp:0<p.γ) (left:5*z≤2*(-Real.log p.ε)) (right:2*(-Real.log p.ε)≤7*z)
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
  obtain ⟨_,_,nt,lo,hi,tail⟩:=CentralUnits.scales eq large floor (subprice.trans ct) uone (ucap.trans (le_monomial z1 big (by decide))) nz ep left right
  change (p.n:ℝ)=t^100 at nt;change t^120≤h at lo;change h*p.ε*(p.n:ℝ)*t^12≤1 at tail
  have t1:1≤t:=by linarith only [ct,c128]
  have h1:1≤h:=(one_le_pow₀ t1).trans lo
  let g:=p.γ/p.R
  have gp:0<g:=div_pos yp rp
  have id:g^2*C=1:=by dsimp only [g,C];field_simp
  have gr:g≤1/8:=by
    apply (sq_le_sq₀ gp.le (by norm_num : (0:ℝ)≤1/8)).mp
    nlinarith only [id,mul_le_mul_of_nonneg_left c128 (sq_nonneg g)]
  have nc:(p.n:ℝ)*C≤h:=by
    calc
      _ ≤ t^100*t:=by rw [nt];gcongr
      _ = t^101:=by ring
      _ ≤ t^120:=pow_le_pow_right₀ t1 (by decide)
      _ ≤ h:=lo
  let k:ℕ:=(p.n:ℕ)-1
  have kn:k+1=(p.n:ℕ):=by dsimp only [k];have :=p.n.pos;omega
  have repr:(k:ℝ)+1=p.n:=by exact_mod_cast kn
  have size:z≤(p.n:ℝ)-1:=eq ▸ Real.log_le_sub_one_of_pos nz
  have kp:0<k:=by exact_mod_cast (show (0:ℝ)<k by linarith only [repr,size,large])
  have strong:=cost
  have easy:(T:ℝ)*(h*p.ε)≤C:=by nlinarith only [strong,mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (zero_le_one.trans h1) ep.le)]
  have logb:=(CentralSmall.logarithm eq large nz ep (by linarith : 1≤C) h1 cl left right easy).resolve_right c128.not_gt
  have acc:h*p.ε*(p.n:ℝ)≤1:=by
    calc
      _ ≤ h*p.ε*(p.n:ℝ)*t^12:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=12) t1) (show 0≤h*p.ε*(p.n:ℝ) by positivity)
      _ ≤ _:=tail
  have thousand:1024≤h:=by
    have p4:128≤t:=c128.trans ct
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) p4 2
    have upper: t^2≤h:=(pow_le_pow_right₀ t1 (by decide : 2≤120)).trans lo
    linarith only [sq,upper]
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
