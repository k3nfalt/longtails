import LongTails.Proofs.SeparableLogisticDimer.CommonCap
import LongTails.Proofs.SeparableLogisticDimer.LargeSamples
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (directLog)
open LongTails.Proofs.SeparableLogisticThreeRow.Comparison (G P H D lower generalFloor)
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section
lemma mild (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let c:=(p.R/p.γ)^2
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    64≤c → c≤1/sqrt p.ε → log c≤10^34+log (D+5):=by
  intro c D cm hc
  have nr:5≤(p.n:ℝ):=by exact_mod_cast n5
  have eight:p.ε<1/8:=by nlinarith only [prec,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num:0≤(5:ℝ)) nr 2) ep.le,ep]
  have g1:G p=1:=min_eq_left (by linarith only [eight,Real.log_two_gt_d9])
  have base:=generalFloor (p:=p) (by omega) ep (by linarith only [eight,Real.log_two_gt_d9])
  change ⌊G p*c*min c (1/sqrt p.ε)/exp (10^34)⌋₊≤_ at base
  rw [g1,one_mul,min_eq_left hc] at base
  have lo:c*c/exp (10^34)≤D+1:=by
    apply (Nat.lt_floor_add_one _).le.trans
    dsimp only [D]
    exact_mod_cast Nat.add_le_add_right base 1
  have cp:0<c:=by linarith only [cm]
  have ce:c≤(D+5)*exp (10^34):=by
    have small:=(div_le_iff₀ (exp_pos _)).mp lo
    nlinarith only [small,exp_pos ((10:ℝ)^34),mul_nonneg cp.le (show 0≤c-1 by linarith only [cm])]
  have lg:=log_le_log cp ce
  have dp:0≤D:=Nat.cast_nonneg _
  rw [log_mul (by linarith only [dp]) (exp_pos _).ne',log_exp] at lg
  linarith only [lg]

lemma margin (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    max 64 n≤c → c≤1/sqrt p.ε →
    ∀U F:ℝ, 0≤U → U≤(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ) →
    U≤commonCap p.n c p.ε → D≤F →
    (1024≤n → 2048*(1+log (256*c))≤S → (horizon n c S:ℝ)≤F) →
    log (1+U)≤10^41*log (1+F):=by
  intro n c S D gate hc U F up old held df fresh
  obtain ⟨cm,nc⟩:=max_le_iff.mp gate
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have cp:0<c:=by linarith only [cm]
  have lc:=log_nonneg (show 1≤c by linarith only [cm])
  have d1:1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec (by linarith only [cm])
  have f1:=d1.trans df
  have fg:log 2≤log (1+F):=log_le_log (by norm_num) (by linarith only [f1])
  have d5:=log_le_log (by linarith only [d1]:0<D+5) (by linarith only [df]:D+5≤F+5)
  have lg:log (F+5)≤3*log (1+F):=by
    have h:=log_le_log (by linarith only [f1]:0<F+5) (show F+5≤(1+F)^3 by nlinarith only [f1,mul_nonneg (by linarith only [f1]:0≤F-1) (sq_nonneg (F+1)),sq_nonneg (F-1)])
    rw [log_pow] at h;norm_num at h;exact h
  have u0:0<1+U:=by linarith only [up]
  have ne:n*p.ε≤1:=by
    have w:n≤n^2:=by nlinarith only [nr,sq_nonneg (n-1)]
    nlinarith only [prec,mul_le_mul_of_nonneg_right w ep.le,show n=(p.n:ℝ) from rfl]
  have direct:=directLog p ep ne nc
  have bound:=log_le_log u0 (by linarith only [old]:1+U≤1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))
  change log (1+_)≤40+2*log c+12*S at direct
  by_cases warm:2048*(1+log (256*c))≤S
  · have l256:=log_le_log cp (show c≤256*c by linarith only [cp])
    have enough:1024*(1+log c)≤S:=by linarith only [warm,l256,lc]
    have ss:1024≤S:=by linarith only [enough,lc]
    have ac:=commonPrice p.n nr nc ep prec (show S=log (1/((p.n:ℝ)*p.ε))/12 from rfl) warm
    have lowU:=log_le_log u0 (by linarith only [held]:1+U≤1+(commonCap p.n c p.ε:ℝ))
    have d:log (1+U)≤64*wanted n c S:=by
      rw [wanted,mul_min_of_nonneg _ _ (by norm_num)]
      apply le_min (by linarith only [direct,bound,ss,enough]) _
      change log (1+_)≤64*n*(1+log (c/n)+log (1+S/n)) at ac
      linarith only [lowU,ac]
    by_cases big:1024≤n
    · have a:=gain big nc warm
      have b:=log_le_log (by positivity:0<(horizon n c S:ℝ)+5) (by linarith only [fresh big warm]:(horizon n c S:ℝ)+5≤F+5)
      linarith only [d,a,b,lg,fg,log_two_gt_d9]
    · have z:=tinyWanted (S:=S) (u:=n) (by linarith only [nr]) nc (lt_of_not_ge big).le (by linarith only [ss])
      have rank:=oneRank p n5 cm enough
      change log (c*S)≤8+log (D+5) at rank
      linarith only [d,z,rank,d5,lg,fg,log_two_gt_d9]
  · have cash:=lt_of_not_ge warm
    rw [log_mul (by norm_num) cp.ne',show log 256=8*log 2 by rw [show (256:ℝ)=2^8 by norm_num,log_pow];norm_num] at cash
    have pow:=mild p n5 ep prec cm hc
    change log c≤10^34+log (D+5) at pow
    linarith only [direct,bound,cash,pow,d5,lg,fg,log_two_gt_d9]
end
end LongTails.Proofs.SeparableLogisticDimer
