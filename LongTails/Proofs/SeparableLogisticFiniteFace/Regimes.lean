import LongTails.Proofs.SeparableLogisticFiniteFace.Comparison
import LongTails.Proofs.SeparableLogisticDimer.Regimes
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticDimer
open LongTails.Algorithms.SeparableLogisticFiniteFace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
lemma offered (p:Params):SeparableLogisticLossGD.budget p (0:Fin 1)≤available p:=by
  unfold SeparableLogisticLossGD.budget
  exact (min_le_right ..).trans ((min_le_right ..).trans (rendered p).le)

lemma boundary (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n6:6≤(p.n:ℕ))(n24:(p.n:ℕ)≤24)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=2+n^2/((n-2)^2-2)
    let X:=n+log (2/p.ε)/log (4/max p.ε (c-C))
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    16/5≤c → c≤6 → c-C≤1/10^15 →
    X≤8192*(1+D) ∧ U≤10^18*X+1 ∧ 1+U≤10^22*(1+D):=by
  intro n c C X U D cm cu near
  have nr:6≤n:=by dsimp only [n];exact_mod_cast n6
  have ne:n*p.ε≤1:=by
    change n^2*p.ε<1 at prec
    nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr,sq_nonneg (n-1)]) ep.le]
  have good:eligible p:=⟨n6,n24,ne,near⟩
  have cap:=offered p
  rw [available,ite_eq_left good] at cap
  have uc:=cap.trans (min_le_left ..)
  have xp:0≤X:=by
    have e1:p.ε≤1:=by nlinarith only [ne,mul_le_mul_of_nonneg_right nr ep.le,ep.le]
    have q0:0<max p.ε (c-C):=ep.trans_le (le_max_left ..)
    have q1:max p.ε (c-C)≤1:=max_le e1 (by linarith only [near])
    exact add_nonneg (by linarith only [nr]) (div_nonneg (log_nonneg ((one_le_div ep).mpr (by linarith only [e1]))) (log_nonneg ((one_le_div q0).mpr (by linarith only [q1]))))
  have cast:U≤(⌈10^18*X⌉₊:ℝ):=Nat.cast_le.mpr uc
  have rounded:=Nat.ceil_lt_add_one (show 0≤10^18*X by positivity)
  have lower:=windowPrice p rp gp ep (by omega) n24 prec cm cu (by linarith only [near])
  change X≤8192*(1+D) at lower
  have d0:0≤D:=Nat.cast_nonneg _
  exact ⟨lower,cast.trans rounded.le,by linarith only [lower,cast,rounded,d0]⟩

lemma powers (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=2+n^2/((n-2)^2-2)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    3≤c → c≤1/sqrt p.ε → (6≤(p.n:ℕ) ∨ c≤16/5 ∨ C+1/10^15≤c) →
    log (1+U)≤10^10*log (1+D):=by
  intro n c C U D cm cH region
  by_cases prev:25≤(p.n:ℕ) ∨ c≤16/5 ∨ 6≤c
  · exact matchedPowers p n5 ep rp gp prec cm cH prev
  push Not at prev
  obtain ⟨small,middle,cap⟩:=prev
  have d1:1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec cm
  have lg:=log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [d1]:2≤1+D)
  by_cases far:1/10^15≤c-C
  · have r:=supercritical p rp gp ep n5 (by omega) prec middle.le cap.le far
    change log (1+U)≤10000*log (1+D) at r
    linarith only [r,lg,log_two_gt_d9]
  have more:6≤(p.n:ℕ):=by rcases region with h|h|h;exact h;linarith only [middle,h];linarith only [lt_of_not_ge far,h]
  have r:=(boundary p rp gp ep more (by omega) prec middle.le cap.le (le_of_not_ge far)).2.2
  change 1+U≤10^22*(1+D) at r
  have logU:=log_le_log (by have uu:0≤U:=Nat.cast_nonneg _;linarith only [uu]:0<1+U) r
  rw [log_mul (by norm_num) (by linarith only [d1]),log_pow] at logU
  norm_num only [Nat.cast_ofNat] at logU
  have l10:=log_le_sub_one_of_pos (by norm_num:0<(10:ℝ))
  linarith only [logU,lg,log_two_gt_d9,l10]
end LongTails.Proofs.SeparableLogisticFiniteFace
