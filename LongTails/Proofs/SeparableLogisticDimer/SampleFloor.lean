import LongTails.Theorems.SeparableLogisticLossGDLowerBound
namespace LongTails.Proofs.SeparableLogisticDimer.Sample
noncomputable section
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real
set_option maxRecDepth 8192 in

lemma floorOne (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1)
    (cm:3≤(p.R/p.γ)^2):1≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  have nr:5≤(p.n:ℝ):=by exact_mod_cast n5
  have acc:(p.n:ℝ)*p.ε≤log 2:=by
    have sq:(p.n:ℝ)*2≤(p.n:ℝ)^2:=by nlinarith only [nr,sq_nonneg ((p.n:ℝ)-2)]
    nlinarith only [prec,mul_le_mul_of_nonneg_right sq ep.le,log_two_gt_d9]
  have small:2+2/((p.n:ℝ)-2)≤(p.R/p.γ)^2:=by
    have h:2/((p.n:ℝ)-2)≤1:=(div_le_one (by linarith only [nr])).mpr (by linarith only [nr])
    linarith only [h,cm]
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  rw [ite_eq_right (show ¬(p.n:ℕ)≤2 by omega),ite_eq_left ⟨by omega,small,acc⟩]

set_option exponentiation.threshold 100 in

lemma sampleFloor {p:Params} (ep:0<p.ε) (rp:0<p.R) (yp:0<p.γ) (cm:3≤(p.R/p.γ)^2)
    (big:512≤(p.n:ℕ)) (precision:(p.n:ℝ)^2*p.ε<1) :
    ⌊(p.n:ℝ)/2^18000⌋₊ ≤ SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) := by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let H:=1/Real.sqrt p.ε
  let β:=max 0 (1-2/c)
  let H₀:=max n H
  let g₀:=p.γ/(2*p.R)
  let Z:=H₀/(128*Real.log (16*H₀))
  let X:=max 1 Z
  let G:=X^(min 1 (g₀*Real.sqrt (Real.log X))/2^30)
  have nc:512≤n:=by dsimp only [n];exact_mod_cast big
  have np:0<n:=by linarith
  change 3≤c at cm
  have n3:(p.n:ℕ)≠3:=by omega
  have n2:(p.n:ℕ)≠2:=by omega
  have cp:0<c:=by linarith
  have pr:3/2≤p.R/p.γ:=by
    dsimp only [c] at cm
    by_contra! h; nlinarith only [mul_self_lt_mul_self (div_pos rp yp).le h,cm]
  have pr':(3/2)*p.γ≤p.R:=(le_div_iff₀ yp).mp pr
  have na:¬7*p.R≤10*p.γ:=by linarith
  have ang:p.γ/p.R≤7/10:=by apply (div_le_iff₀ rp).mpr;linarith
  change n^2*p.ε<1 at precision
  have moist:n*p.ε≤1:=by nlinarith only [precision,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nc,sq_nonneg (n-1)]) ep.le]
  have e512:p.ε≤1/512:=by nlinarith only [moist,mul_le_mul_of_nonneg_right nc ep.le]
  have acc:1/2≤log 2-p.ε:=by linarith only [e512,log_two_gt_d9]
  have mass: n≤max 1 (β*log (2/p.ε))/p.ε:=(le_div_iff₀ ep).mpr (moist.trans (le_max_left ..))
  have nL: n≤log (2/p.ε)/p.ε:=by
    apply (le_div_iff₀ ep).mpr
    apply moist.trans
    apply (le_log_iff_exp_le (by positivity)).mpr
    apply (le_div_iff₀ ep).mpr
    nlinarith only [mul_le_mul_of_nonneg_right exp_one_lt_d9.le ep.le,e512]
  have den35: (2:ℝ)^35≤2^18000:=pow_le_pow_right₀ (by norm_num) (by decide)

  have Q: 1/2≤max 0 (c-2)*(log 2-p.ε):=by
    nlinarith only [mul_le_mul_of_nonneg_left acc (le_max_left 0 (c-2)),le_max_right 0 (c-2),cm]
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  rw [ite_eq_right (fun ht=>n3 ht.1)]
  by_cases dense:128*(1+log H)≤n ∧ n≤H ∧ 2^76*(1+log H)^3≤c
  · rw [ite_eq_left dense];apply Nat.floor_le_floor
    change n/2^18000≤c*H/2^18000
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact dense.2.1.trans (le_mul_of_one_le_left (np.le.trans dense.2.1) (by linarith))
  · rw [ite_eq_right dense]
    by_cases practical:H₀≤n*G
    · rw [ite_eq_left practical,min_eq_left mass];apply Nat.floor_le_floor
      change n/2^18000≤max 0 (c-2)*(log 2-p.ε)*n/2^40
      have h:(2:ℝ)^41≤2^18000:=pow_le_pow_right₀ (by norm_num) (by decide)
      apply (div_le_div_of_nonneg_left np.le (by positivity) h).trans
      have half:=mul_le_mul_of_nonneg_right Q np.le
      norm_num at half ⊢;linarith only [half]
    · rw [ite_eq_right practical,ite_eq_right (fun ht=>n3 ht.1),ite_eq_right n2,ite_eq_right na]
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_left ..)
      rw [ite_eq_left (show 512≤(p.n:ℕ) ∧ p.ε≤1/512 ∧ p.γ/p.R≤7/10 from ⟨big,e512,ang⟩),min_eq_left nL]
      apply Nat.floor_le_floor
      exact (div_le_div_of_nonneg_left np.le (by positivity) den35).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left np.le (by linarith : 1≤c)) (by positivity))
set_option exponentiation.threshold 18000 in

lemma sampleLog {p:Params} (ep:0<p.ε) (rp:0<p.R) (yp:0<p.γ) (cm:3≤(p.R/p.γ)^2)
    (precision:(p.n:ℝ)^2*p.ε<1) :
    log (p.n:ℝ)≤18000*log 2+log (2+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)) := by
  let D:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have dd:0<(2:ℝ)+D:=by positivity
  have val:(p.n:ℝ)≤2^18000*(2+(D:ℝ)):=by
    by_cases big:512≤(p.n:ℕ)
    · have a:=sampleFloor ep rp yp cm big precision
      change _≤D at a
      have v:=Nat.lt_floor_add_one ((p.n:ℝ)/2^18000)
      have h:(p.n:ℝ)/2^18000≤2+(D:ℝ):=by linarith only [Nat.cast_le (α:=ℝ).mpr a,v]
      exact (div_le_iff₀' (by positivity : (0:ℝ)<2^18000)).mp h
    · have h:(p.n:ℝ)<512:=by exact_mod_cast lt_of_not_ge big
      have P:(2:ℝ)^9≤2^18000:=pow_le_pow_right₀ (by norm_num) (by decide)
      have d1:1≤2+(D:ℝ):=by linarith only [Nat.cast_nonneg (α:=ℝ) D]
      exact h.le.trans ((by convert P using 1; norm_num : (512:ℝ)≤(2:ℝ)^18000).trans (le_mul_of_one_le_right (by positivity) d1))
  have h:=log_le_log np val
  rwa [log_mul (by positivity) dd.ne',log_pow,Nat.cast_ofNat] at h
end
end LongTails.Proofs.SeparableLogisticDimer.Sample
