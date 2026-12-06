import LongTails.Proofs.SeparableLogisticPairedClock.PowerRank
import LongTails.Proofs.SeparableLogisticPairedClock.PowerUpper
import LongTails.Proofs.SeparableLogisticThreeRow.Comparison

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real
open LongTails.Proofs.SeparableLogisticThreeRow.Comparison (G P H D lower generalFloor)

namespace LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
noncomputable section

lemma comparison (p:Params){k:ℝ}(kp:1≤k)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(precision:p.ε<1/(p.n:ℝ)^2):
    let c:=(p.R/p.γ)^2
    let U:=OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
    let F:=OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    max 64 (p.n:ℝ)≤c → c≤1/sqrt p.ε →
    ((k+1)*log (p.n:ℝ)≤k*log c ∨ (2*k+1)*log (p.n:ℝ)≤k*log (c*S)) →
      log (1+(U:ℝ))≤6400*(2*k+1)*(10^34+log ((F:ℝ)+5)):=by
  intro c U F S cond hc volume
  obtain ⟨big,nc⟩:=max_le_iff.mp cond
  have nr:5≤(p.n:ℝ):=by exact_mod_cast n5
  have np:0<(p.n:ℝ):=by linarith only [nr]
  have n1:1≤(p.n:ℝ):=by linarith only [nr]
  have eps:p.ε*(p.n:ℝ)^2<1:=(lt_div_iff₀ (sq_pos_of_pos np)).mp precision
  have tiny:(p.n:ℝ)*p.ε≤1:=by nlinarith only [eps,mul_le_mul_of_nonneg_left n1 (mul_nonneg np.le ep.le)]
  have eight:p.ε<1/8:=by nlinarith only [eps,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num:0≤(5:ℝ)) nr 2) ep.le,ep]
  have g1:G p=1:=min_eq_left (by linarith only [eight,Real.log_two_gt_d9])
  have base:=generalFloor (p:=p) (by omega) ep (by linarith only [eight,Real.log_two_gt_d9])
  change ⌊G p*c*min c (1/sqrt p.ε)/exp (10^34)⌋₊≤F at base
  rw [g1,one_mul,min_eq_left hc] at base
  have lo:c*c/exp (10^34)≤(F:ℝ)+1:=by
    apply (Nat.lt_floor_add_one _).le.trans
    exact_mod_cast Nat.add_le_add_right base 1
  have cp:0<c:=by linarith only [big]
  have val:log c≤10^34+log ((F:ℝ)+5):=by
    have ce:c≤((F:ℝ)+5)*exp (10^34):=by
      have small:= (div_le_iff₀ (exp_pos _)).mp lo
      nlinarith only [small,exp_pos ((10:ℝ)^34),mul_nonneg cp.le (show 0≤c-1 by linarith only [big])]
    have lg:= log_le_log cp ce
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at lg
    linarith only [lg]
  have l:=log_nonneg (show 1≤(F:ℝ)+5 by linarith only [Nat.cast_nonneg (α:=ℝ) F])
  have k1:0≤k-1:=by linarith only [kp]
  by_cases money:1024*(1+log c)≤S
  · have up:=upperProfile p ep tiny n5 big nc money
    have down:=lowerProfile p n5 kp big nc money volume
    nlinarith only [up,down,kp]
  · have res:=directLog p ep tiny nc
    change log (1+(U:ℝ))≤40+2*log c+12*S at res
    nlinarith only [res,lt_of_not_ge money,val,l,kp,mul_nonneg k1 l]

private lemma positive {p:Params} (ep:0<p.ε) (cm:64≤(p.R/p.γ)^2) (n5:5≤(p.n:ℕ))
    (prec:(p.n:ℝ)^2*p.ε<1) : 1≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) := by
  have nlarge:5≤(p.n:ℝ):=by exact_mod_cast n5
  have acc:(p.n:ℝ)*p.ε≤log 2:=by
    have sq:(p.n:ℝ)*2≤(p.n:ℝ)^2:=by nlinarith only [nlarge,sq_nonneg ((p.n:ℝ)-2)]
    nlinarith only [prec,mul_le_mul_of_nonneg_right sq ep.le,log_two_gt_d9]
  have small:2+2/((p.n:ℝ)-2)≤(p.R/p.γ)^2:=by
    have h:2/((p.n:ℝ)-2)≤1:=(div_le_one (by linarith)).mpr (by linarith)
    linarith
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  rw [ite_eq_right (show ¬(p.n:ℕ)≤2 by omega),ite_eq_left ⟨by omega,small,acc⟩]
private lemma absorb {D U k:ℝ} (dp:1≤D) (kp:1≤k)
    (h:log (1+U)≤6400*(2*k+1)*(10^34+log (D+5))) :
    log (1+U)≤10^39*(2*k+1)*log (1+D):=by
  have flo:=log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [dp]:2≤1+D)
  have arg:D+5≤(1+D)^3:=by nlinarith only [dp,mul_nonneg (by linarith only [dp]:0≤D-1) (sq_nonneg (D+1)),sq_nonneg (D-1)]
  have top:=log_le_log (by linarith only [dp]:0<D+5) arg
  rw [log_pow] at top
  norm_num only [Nat.cast_ofNat] at top
  have cost:6400*(10^34+log (D+5))≤10^39*log (1+D):=by linarith only [flo,top,log_two_gt_d9]
  have y:=mul_le_mul_of_nonneg_right cost (by linarith only [kp]:0≤2*k+1)
  linarith only [h,y]
lemma exactComparison (p:Params){k:ℝ}(kp:1≤k)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(precision:p.ε<1/(p.n:ℝ)^2):
    let c:=(p.R/p.γ)^2
    let U:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    max 64 (p.n:ℝ)≤c → c≤1/sqrt p.ε →
    ((k+1)*log (p.n:ℝ)≤k*log c ∨ (2*k+1)*log (p.n:ℝ)≤k*log (c*S)) →
      log (1+(U:ℝ))≤10^39*(2*k+1)*log (1+(D:ℝ)):=by
  intro c U D S cond hc volume
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have eps:(p.n:ℝ)^2*p.ε<1:=by simpa only [mul_comm] using (lt_div_iff₀ (sq_pos_of_pos np)).mp precision
  have d:=positive ep ((le_max_left ..).trans cond) n5 eps
  exact absorb (by exact_mod_cast d) kp
    (LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison.comparison p kp n5 ep precision cond hc volume)

end
end LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
