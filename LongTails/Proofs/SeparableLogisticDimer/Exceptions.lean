import LongTails.Proofs.SeparableLogisticDimer.Gain
import LongTails.Proofs.SeparableLogisticDimer.SampleUpper
import LongTails.Proofs.SeparableLogisticDimer.SampleFloor
import LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (price)

lemma oneRank (p:Params)(n5:5≤(p.n:ℕ)):
    let c:=(p.R/p.γ)^2
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    64≤c → 1024*(1+log c)≤S → log (c*S)≤8+log (D+5):=by
  intro c S D cm prec
  have cp:0<c:=by linarith only [cm]
  have lc:=log_nonneg (show 1≤c by linarith only [cm])
  have ss:1024≤S:=by linarith only [prec,lc]
  have sp:0<S:=by linarith only [ss]
  have rank:=price p (m:=1) (by decide) (by omega) cm (by change 10*(2:ℝ)≤c;linarith only [cm]) (by change 8*(2:ℝ)*(1+log c)≤S;linarith only [prec,lc])
  change min (⌊exp S⌋₊-4) ⌊(S*c/(16*2^2))^1⌋₊≤_ at rank
  norm_num only [pow_one,show (16:ℝ)*2^2=64 by norm_num] at rank
  have ce:c≤exp (S/2):=by rw [←exp_log cp];apply exp_monotone;linarith only [prec,lc]
  have se:S≤2*exp (S/2):=by linarith only [add_one_le_exp (S/2)]
  have cash:c*S≤2*exp S:=by
    have z:=mul_le_mul ce se sp.le (exp_pos _).le
    rw [show exp S=exp (S/2)*exp (S/2) by rw [←exp_add];congr 1; ring]
    linarith only [z]
  have cap:4≤⌊exp S⌋₊:=Nat.le_floor (by exact_mod_cast (show 4≤exp S by linarith only [add_one_le_exp S,ss]))
  have money:c*S≤64*(D+5):=by
    rcases min_cases (⌊exp S⌋₊-4) ⌊S*c/64⌋₊ with ⟨eq,_⟩|⟨eq,_⟩
    · rw [eq] at rank
      have p1:=Nat.lt_floor_add_one (exp S)
      have small:⌊exp S⌋₊≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)+4:=by omega
      have l: (⌊exp S⌋₊:ℝ)≤D+4:=by dsimp only [D]; exact_mod_cast small
      have d0:0≤D:=Nat.cast_nonneg _
      linarith only [cash,p1,l,d0]
    · rw [eq] at rank
      have l:(⌊S*c/64⌋₊:ℝ)≤D:=Nat.cast_le.mpr rank
      linarith only [Nat.lt_floor_add_one (S*c/64),l,show c*S=S*c by ring]
  have lg:=log_le_log (mul_pos cp sp) money
  rw [log_mul (by norm_num) (by have d0:0≤D:=Nat.cast_nonneg _;linarith : D+5≠0),
      show log 64=6*log 2 by rw [show (64:ℝ)=2^6 by norm_num,log_pow];norm_num] at lg
  linarith only [lg,log_two_lt_d9]

lemma tinyWanted {c S u:ℝ} (u0:1≤u)(uc:u≤c)(us:u≤1024)(ss:1≤S):
    wanted u c S≤1024*(2+log (c*S)):=by
  have up:0<u:=by linarith
  have cp:0<c:=up.trans_le uc
  have sp:0<S:=by linarith
  have sc:S/u≤S:=div_le_self sp.le u0
  have la:=log_le_log (div_pos cp up) (div_le_self cp.le u0)
  have lb:=log_le_log (show 0<1+S/u by positivity) (show 1+S/u≤2*S by linarith only [sc,ss])
  rw [log_mul (by norm_num) sp.ne'] at lb
  have z:1+log (c/u)+log (1+S/u)≤2+log (c*S):=by rw [log_mul cp.ne' sp.ne'];linarith only [la,lb,log_two_lt_d9]
  have b0:0≤2+log (c*S):=by have :=log_nonneg (one_le_mul_of_one_le_of_one_le (u0.trans uc) ss);linarith
  exact (min_le_right ..).trans ((mul_le_mul_of_nonneg_left z up.le).trans (mul_le_mul_of_nonneg_right us b0))

lemma largeU {c S:ℝ} (cm:64≤c)(pos:0≤S):
    min (48*S) (c*(6+log (1+12*S/c)))≤48*wanted c c S:=by
  rw [wanted,div_self (by linarith only [cm]:c≠0),log_one,add_zero,mul_min_of_nonneg _ _ (by norm_num)]
  apply min_le_min le_rfl
  have cp:0<c:=by linarith
  have z:0≤S/c:=div_nonneg pos cp.le
  have e:=log_le_log (show 0<1+12*S/c by positivity) (show 1+12*S/c≤16*(1+S/c) by rw [mul_div_assoc];linarith only [z])
  rw [log_mul (by norm_num) (by positivity : 1+S/c≠0), show log 16=4*log 2 by rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num] at e
  have l:= log_nonneg (by linarith only [z]:1≤1+S/c)
  nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [e,l,log_two_lt_d9] : 6+log (1+12*S/c)≤48*(1+log (1+S/c))) cp.le]

end
end LongTails.Proofs.SeparableLogisticDimer
