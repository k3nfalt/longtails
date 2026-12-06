import LongTails.Proofs.SeparableLogisticDimer.PairBudget
import LongTails.Proofs.SeparableLogisticDimer.PairUpper
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticDimer.Pair
noncomputable section
lemma comparison (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))
    (prec:(p.n:ℝ)^2*p.ε<1)(cm:16/5≤(p.R/p.γ)^2)(cu:(p.R/p.γ)^2≤64)
    (sector:25≤(p.n:ℕ) ∨ 6≤(p.R/p.γ)^2):
    log (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))≤10^9*log (1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)):=by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let S:=log (1/(n*p.ε))/12
  let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
  let k:ℕ:=(p.n:ℕ)-2
  change log (1+U)≤10^9*log (1+D)
  have old:=Sample.sampleLog ep rp gp (by linarith only [cm]:3≤(p.R/p.γ)^2) prec
  change log n≤18000*log 2+log (2+D) at old
  have d1:1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec (by linarith only [cm])
  have fg:=log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [d1]:2≤1+D)
  have hD:log (2+D)≤log 2+log (1+D):=by
    have h:=log_le_log (by linarith only [d1]:0<2+D) (show 2+D≤2*(1+D) by linarith only [d1])
    rwa [log_mul (by norm_num) (by linarith only [d1])] at h
  have upper:=upperPrice p n5 ep prec (by linarith only [cm]) cu
  change log (1+U)≤1000+log n+c*log (1+S) at upper
  have nonnegS:0≤S:=by
    have nr:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) by omega)
    have ne:n*p.ε≤1:=by
      change n^2*p.ε<1 at prec
      nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr,sq_nonneg (n-1)]) ep.le]
    dsimp only [S]
    exact div_nonneg (log_nonneg ((one_le_div (mul_pos (zero_lt_one.trans_le nr) ep)).mpr ne)) (by norm_num)
  have upper : log (1+U)≤1000+log n+64*log (1+S) := by
    change c≤64 at cu
    linarith only [upper,mul_le_mul_of_nonneg_right cu (log_nonneg (by linarith only [nonnegS]:1≤1+S))]
  by_cases neat:log n<S
  · have inc:=accessible p n5 rp gp ep cm cu prec neat
    have r:=termPrice p rp gp ep (k:=k) c rfl cm cu (by
      rcases sector with n25|c6
      · exact geometry cm (by exact_mod_cast (show 23≤k by dsimp only [k];omega))
      · exact geometrySix c6 (by exact_mod_cast (show 3≤k by dsimp only [k];omega)))
    change S≤1000+400*(_ :ℝ) at r
    have lr:S≤1000+400*D:=by linarith only [r,show ((LongTails.Proofs.SeparableLogisticRepeatedBudget.term p 2 k:ℕ):ℝ)≤D from Nat.cast_le.mpr inc]
    have pS:0<1+S:=by
      have nr:1≤n:=by dsimp only [n]; exact_mod_cast (show 1≤(p.n:ℕ) by omega)
      linarith only [neat,log_nonneg nr]
    have lg:=log_le_log pS (show 1+S≤1024*(1+D) by linarith only [lr,d1])
    rw [log_mul (by norm_num) (by linarith only [d1]),show log 1024=10*log 2 by rw [show (1024:ℝ)=2^10 by norm_num,log_pow];norm_num] at lg
    linarith only [lg,upper,old,hD,fg,log_two_gt_d9]
  · have nr:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) by omega)
    have np:=zero_lt_one.trans_le nr
    have sl:0≤S:=by
      have nn:n≤n^2:=by nlinarith only [nr,sq_nonneg (n-1)]
      have ne:n*p.ε≤1:=by change n^2*p.ε<1 at prec;linarith only [prec,mul_le_mul_of_nonneg_right nn ep.le]
      exact div_nonneg (log_nonneg ((one_le_div (by positivity)).mpr ne)) (by norm_num)
    have lg:=log_le_log (by linarith only [sl]:0<1+S) (show 1+S≤n by linarith only [le_of_not_gt neat,log_le_sub_one_of_pos np])
    linarith only [upper,lg,old,hD,fg,log_two_gt_d9]
end
end LongTails.Proofs.SeparableLogisticDimer.Pair
