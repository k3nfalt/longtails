import LongTails.Proofs.SeparableLogisticDimer.PairComparison
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticDimer.Pair
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in

lemma thresholdWindow (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1)
    (cm:3≤(p.R/p.γ)^2)(cu:(p.R/p.γ)^2≤16/5):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C₂:=2+n^2/((n-2)^2-2)
    let X:=n+log (2/p.ε)/log (4/max p.ε (c-C₂))
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    U≤2^33*X+1 ∧ X≤65536*(1+D) := by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let L:=log (2/p.ε)
  let C₂:=2+n^2/((n-2)^2-2)
  let X:=n+L/log (4/max p.ε (c-C₂))
  let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
  change U≤2^33*X+1 ∧ X≤65536*(1+D)
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have ne:n*p.ε<log 2:=by
    change n^2*p.ε<1 at prec
    nlinarith only [mul_le_mul_of_nonneg_right (show 2*n≤n^2 by nlinarith only [nr,sq_nonneg (n-2)]) ep.le,prec,log_two_gt_d9]
  have ep1:p.ε≤1:=by nlinarith only [ne,mul_le_mul_of_nonneg_right (show 1≤n by linarith only [nr]) ep.le,log_two_lt_d9]
  have c2:2≤C₂:=by
    have ds:0<(n-2)^2-2:=by nlinarith only [nr,sq_nonneg (n-5)]
    dsimp only [C₂];linarith only [div_nonneg (sq_nonneg n) ds.le]
  have rawp:0<max p.ε (c-C₂):=ep.trans_le (le_max_left ..)
  have rawu:max p.ε (c-C₂)<4:=max_lt (by linarith only [ep1]) (by change c≤16/5 at cu;linarith only [cu,c2])
  have den:=log_pos ((one_lt_div rawp).mpr rawu)
  have lx:0≤L:=log_nonneg ((one_le_div ep).mpr (by linarith only [ep1]))
  have nx:n≤X:=by dsimp only [X];linarith only [div_nonneg lx den.le]
  have xp:0<X:=np.trans_le nx
  have low:⌊X/65536⌋₊≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
    unfold SeparableLogisticLossGDLowerBound.budget
    dsimp only
    apply le_trans _ (le_max_left ..)
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (le_max_right ..)
    rw [ite_eq_left ⟨by omega,cm,cu,ne⟩]
  have hi:SeparableLogisticLossGD.budget p (0:Fin 1)≤⌈2^33*X⌉₊:=by
    unfold SeparableLogisticLossGD.budget
    dsimp only
    apply (min_le_left ..).trans
    rw [ite_eq_left (show 4≤(p.n:ℕ) by omega)]
    apply (min_le_left ..).trans
    let q:=max 2 (3-4/c)+1/100
    by_cases collision:4≤(p.n:ℕ) ∧ (p.n:ℕ)≤21 ∧ c≤max (3+8/(2*n-3)) (1+(99/25+2*n*q-(n-2)^2)/q^2)
    · rw [ite_eq_left collision]
      apply (min_le_right ..).trans
      have width:(2:ℝ)^24*n+4≤2^33*X:=by norm_num;linarith only [nx,nr]
      have h:=width.trans (Nat.le_ceil _)
      dsimp only [n] at h;exact_mod_cast h
    · rw [ite_eq_right collision,ite_eq_left ⟨by omega,cm,cu,ne⟩];exact min_le_right ..
  have xd:X≤65536*(1+D):=by
    have z:=Nat.lt_floor_add_one (X/65536)
    linarith only [z,show (⌊X/65536⌋₊:ℝ)≤D from Nat.cast_le.mpr low]
  have z:=Nat.ceil_lt_add_one (a:=2^33*X) (by positivity)
  have hh:U≤(⌈2^33*X⌉₊:ℝ):=Nat.cast_le.mpr hi
  exact ⟨hh.trans z.le,xd⟩

lemma threshold (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1)
    (cm:3≤(p.R/p.γ)^2)(cu:(p.R/p.γ)^2≤16/5):
    log (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))≤100*log (1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)):=by
  let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
  change log (1+U)≤100*log (1+D)
  obtain ⟨hu,hd⟩ := thresholdWindow p n5 ep prec cm cu
  change U ≤ _ at hu
  change _ ≤ 65536*(1+D) at hd
  have d1:1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec cm
  have bound:1+U≤2^50*(1+D):=by linarith only [hu,hd,d1]
  have lg:=log_le_log (by have uu:0≤U:=Nat.cast_nonneg _;linarith only [uu]:0<1+U) bound
  rw [log_mul (by norm_num) (by linarith only [d1]),log_pow] at lg
  have lf:=log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [d1]:2≤1+D)
  norm_num only [Nat.cast_ofNat] at lg;linarith only [lg,lf,log_two_gt_d9]
end
end LongTails.Proofs.SeparableLogisticDimer.Pair
