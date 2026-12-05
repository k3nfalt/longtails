import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.OcticComparison
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceCompiler

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution CalendarDepth
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable def sized (Z P:ℝ):ℝ:=max (max (2^110) (2*(Z/2)^(1/600:ℝ))) ((P/2^82)^(1/894:ℝ))
private lemma pricingRoot {P:ℝ} (pp:0<P):
    let a:=(P/2^82)^(1/894:ℝ)
    0<a ∧ a^894=P/2^82:=by
  intro a
  have pos:0<P/2^82:=by positivity
  refine ⟨Real.rpow_pos_of_pos pos _,?_⟩
  dsimp only [a];rw [←Real.rpow_natCast,←Real.rpow_mul pos.le];norm_num
lemma intervalBill {s P G:ℝ} (big:(2:ℝ)^110≤s) (pp:0<P) (g1:1≤G)
    (fund:s^2680≤P^3*G^2) (cap:P≤s^900):
    let Z:=2*s^600
    let A:=sized Z P
    let F:ℝ:=2^95*A^440
    2^110≤A ∧ A^550≤Z ∧ Z≤4*A^600 ∧ P≤2^82*A^894 ∧
    F≤Z ∧ (2:ℝ)^26*(F/Real.sqrt P)*(Z*Real.sqrt Z)/P≤2^564*G:=by
  intro Z A F
  let k:ℝ:=(P/2^82)^(1/894:ℝ)
  have ⟨kp,kpow⟩:=pricingRoot pp
  change 0<k at kp
  change k^894=P/2^82 at kpow
  have s1:1≤s:=by linarith only [big]
  have sp:=zero_lt_one.trans_le s1
  have half:Z/2=s^600:=by dsimp [Z];ring
  have zn:0≤Z:=by dsimp [Z];positivity
  have eq:A=max (2*s) k:=by
    dsimp only [A,sized];rw [half,←Real.rpow_natCast s 600,←Real.rpow_mul sp.le]
    rw [show ((600:ℕ):ℝ)*(1/600)=1 by norm_num, Real.rpow_one, max_eq_right (show (2:ℝ)^110≤2*s by linarith) ]
  have lo:2*s≤A:=eq ▸ le_max_left ..
  have ah:k≤A:=eq ▸ le_max_right ..
  have ab:2^110≤A:=by linarith only [big,lo]
  have a1:1≤A:=by linarith only [ab]
  have ap:=zero_lt_one.trans_le a1
  have top:P≤2^82*A^894:=by
    have h:=pow_le_pow_left₀ kp.le ah 894
    rw [kpow] at h;linarith only [h]
  have enough:(2:ℝ)^550*s^550≤s^600:=by
    have h:=pow_le_pow_left₀ (by norm_num) big 5
    have aux:(2:ℝ)^550≤s^50:=(by convert h using 1;norm_num [←pow_mul]:(2:ℝ)^550≤s^5).trans
      (pow_le_pow_right₀ s1 (by decide:5≤50))
    convert mul_le_mul_of_nonneg_right aux (pow_nonneg sp.le 550) using 1;ring
  have wide:A^550≤Z:=by
    rw [eq];rcases max_choice (2*s) k with e|e <;> rw [e]
    · rw [mul_pow];dsimp only [Z];nlinarith only [enough,pow_nonneg sp.le 600]
    · apply le_trans _ (show s^600≤Z by dsimp only [Z];linarith only [pow_nonneg sp.le 600])
      apply le_of_not_gt
      intro bad
      have bi:=pow_lt_pow_left₀ bad (pow_nonneg sp.le 600) (by decide:894≠0)
      have up:k^894≤s^900:=kpow.le.trans ((div_le_self pp.le (by norm_num)).trans cap)
      have one:=pow_le_pow_left₀ (pow_nonneg kp.le 894) up 550
      rw [←pow_mul,←pow_mul] at bi one
      exact (not_lt_of_ge (one.trans (pow_le_pow_right₀ s1 (by decide:900*550≤600*894)))) (by simpa only [Nat.mul_comm 550 894] using bi)
  have zmax:Z≤4*A^600:=by
    have z:=pow_le_pow_left₀ sp.le (show s≤A by linarith only [sp,lo]) 600
    dsimp only [Z];nlinarith only [z,pow_nonneg sp.le 600]
  have capF:F≤Z:=by
    have cash:(2:ℝ)^95≤A^110:=by linarith only [ab,show A≤A^110 by simpa only [pow_one] using pow_le_pow_right₀ a1 (by decide:1≤110)]
    dsimp only [F];exact (mul_le_mul_of_nonneg_right cash (pow_nonneg ap.le 440)).trans (by simpa only [←pow_add] using wide)
  have square:F^2*Z^3≤(2^537*G)^2*P^3:=by
    rcases max_choice (2*s) k with e|e <;> rw [←eq] at e
    · dsimp only [F,Z];rw [e,mul_pow]
      nlinarith only [fund,mul_nonneg (pow_nonneg pp.le 3) (sq_nonneg G)]
    · have kge:1≤k:=e ▸ a1
      have sk:s≤k:=by linarith only [lo,e,sp]
      have m:=pow_le_pow_left₀ sp.le sk 1800
      have c1:k^894≤P:=kpow.le.trans (div_le_self pp.le (by norm_num))
      have c2:=pow_le_pow_left₀ (pow_nonneg kp.le 894) c1 3
      have c3:=pow_le_pow_right₀ kge (by decide:2680≤894*3)
      rw [←pow_mul] at c2
      have zz:=mul_le_mul_of_nonneg_left m (pow_nonneg kp.le 880)
      have gp:=mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) g1) (pow_nonneg pp.le 3)
      dsimp only [F,Z];rw [e];nlinarith only [zz,c2,c3,gp,pow_nonneg pp.le 3]
  have rp:=Real.sqrt_pos.mpr pp
  have prod:F*(Z*Real.sqrt Z)≤(2^537*G)*(P*Real.sqrt P):=by
    by_contra! bad
    have u:=sq_lt_sq' (by nlinarith only [show 0≤F*(Z*Real.sqrt Z) from mul_nonneg (by dsimp [F];positivity) (mul_nonneg zn (Real.sqrt_nonneg _)),
      show 0<(2^537*G)*(P*Real.sqrt P) from mul_pos (by positivity) (mul_pos pp rp)]) bad
    rw [mul_pow,mul_pow,mul_pow,mul_pow] at u
    nlinarith only [u,square,Real.sq_sqrt zn,Real.sq_sqrt pp.le,
      congrArg (fun t:ℝ=>F^2*Z^2*t) (Real.sq_sqrt zn),congrArg (fun t:ℝ=>(2^537*G)^2*P^2*t) (Real.sq_sqrt pp.le)]
  refine ⟨ab,wide,zmax,top,capF,?_⟩
  rw [show 2^26*(F/Real.sqrt P)*(Z*Real.sqrt Z)/P=2^26*(F*(Z*Real.sqrt Z))/(P*Real.sqrt P) by ring,
    div_le_iff₀ (mul_pos pp rp)]
  nlinarith only [mul_le_mul_of_nonneg_left prod (show (0:ℝ)≤2^26 by positivity),
    mul_nonneg (zero_le_one.trans g1) (mul_pos pp rp).le]
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution CalendarDepth
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
lemma onDepthInterval {p:Params} {P z Z:ℝ} {d:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (ex:P=(p.R/p.γ)^2) (large:17179869184*((2:ℝ)^d)^2*Z≤P)
    (rich:2*((2:ℝ)^110)^600≤Z) (fund:(Z/2)^(67/15:ℝ)≤P^3*(Real.log Z)^2)
    (cap:P≤(Z/2)^(3/2:ℝ)) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η):
    let Q:ℝ:=2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)
    let D:ℝ:=(2:ℝ)^d*(2^95*(sized Z P)^440)
    let T:=⌊1/(Q*scale (p.n:ℝ) (P-D) p.ε*p.ε)⌋₊
    (∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0)) ∧
    ((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤
      (2:ℝ)^63*P*(P+4)^5*Q*Z^((2:ℝ)^d*2^564)*((T:ℝ)+1):=by
  intro Q D T
  let s:=(Z/2)^(1/600:ℝ)
  have z0:= (basic Y).1
  have zp:0<Z:=by linarith only [z0]
  have pp:0<P:=by linarith only [(basic Y).2.2.2.2.2.1,z0]
  have zz:0<Z/2:=by positivity
  have sp:0<s:=Real.rpow_pos_of_pos zz _
  have hp:0<scale (p.n:ℝ) P p.ε:=mul_pos (pow_pos (by norm_num) _) Y.pop
  have factor j:s^j=(Z/2)^((1/600:ℝ)*(j:ℕ)):=by
    dsimp only [s];rw [←Real.rpow_natCast,←Real.rpow_mul zz.le]
  have six:s^600=Z/2:=by rw [factor];norm_num
  have eq:2*s^600=Z:=by linarith only [six]
  have big:(2:ℝ)^110≤s:=by
    by_contra! bad
    have h:=pow_lt_pow_left₀ bad sp.le (by decide:600≠0)
    rw [six] at h
    exact (not_lt_of_ge ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((mul_comm _ _).le.trans rich))) h
  have hundred:=factor 2680
  have nine:=factor 900
  norm_num at hundred nine
  have old:=intervalBill big pp (basic Y).2.1 (hundred ▸ fund) (nine ▸ cap)
  dsimp only at old;rw [eq] at old
  rcases old with ⟨ab,lo,hi,top,paid,moment⟩
  have bpos:0<(2:ℝ)^95*(sized Z P)^440:=by positivity
  have aq:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
  have flo:16≤D:=by dsimp only [D];nlinarith only [mul_le_mul_of_nonneg_right aq bpos.le,one_le_pow₀ (n:=440) (by linarith only [ab]:1≤sized Z P)]
  have fhi:256*D≤P:=by
    dsimp only [D]
    have grow:=mul_le_mul_of_nonneg_left paid (zero_le_one.trans aq)
    have scale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aq (zero_le_one.trans aq)) zp.le
    nlinarith only [large,grow,scale,mul_nonneg (zero_le_one.trans aq) zp.le]
  have bound:=CutCalendarTransfer.discountedScale Y large flo fhi
  have exponent:(2:ℝ)^26*(D/Real.sqrt P)*(Z*Real.sqrt Z)/P≤((2:ℝ)^d*2^564)*Real.log Z:=by
    dsimp only [D]
    convert mul_le_mul_of_nonneg_left moment (zero_le_one.trans aq) using 1 <;> ring
  have en:Real.exp (2^26*(D/Real.sqrt P)*(Z*Real.sqrt Z)/P)≤Z^((2:ℝ)^d*2^564):=by
    rw [Real.rpow_def_of_pos zp];apply Real.exp_le_exp.mpr;simpa only [mul_comm (Real.log Z)] using exponent
  have target:0<Z^((2:ℝ)^d*2^564):=Real.rpow_pos_of_pos zp _
  exact ⟨universalShift (certifiedCompiler ab) ab lo hi top Y large ex he rp yp step (T:=T) le_rfl,
    relativeToFloor Y ex (mul_pos (pow_pos (by norm_num) _) (pow_pos zp _))
      (mul_pos (pow_pos (by norm_num) _) Y.pop) target
      (bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left en (by positivity)) hp.le))
      (Nat.lt_floor_add_one _).le⟩
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution CalendarDepth
lemma executedOctic {p:Params} {s P:ℝ} (big:(2:ℝ)^110≤s) (bottom:s^894≤P) (top:P≤2^89*s^894)
    (logn:s^600=Real.log (p.n:ℝ)) (accuracy:p.ε=1/(p.n:ℝ)^8)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η):
    let Z:=2*s^600
    let F:ℝ:=2^95*(2*s)^440
    let Q:ℝ:=2^(2^6+20:ℕ)*Z^(200*10^6+8*(2^6-1):ℕ)
    let T:=⌊1/(Q*scale (p.n:ℝ) (P-(2:ℝ)^6*F) p.ε*p.ε)⌋₊
    (∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0)) ∧
    ((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤
      (2:ℝ)^63*P*(P+4)^5*Q*Real.exp (2^569/s)*((T:ℝ)+1) :=
  conditionalOctic (certifiedCompiler (by linarith only [big] : (2:ℝ)^110≤2*s)) big bottom top
    (atOctic big bottom top (by exact_mod_cast p.n.pos) logn accuracy) ex he rp yp step
end
end LogisticRenewal.PilotLedger.Snapshot
