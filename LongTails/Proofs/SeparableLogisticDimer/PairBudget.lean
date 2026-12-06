import LongTails.Proofs.SeparableLogisticDimer.PairPrice
import LongTails.Proofs.SeparableLogisticDimer.SampleFloor
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticRepeatedBudget
namespace LongTails.Proofs.SeparableLogisticDimer.Pair
noncomputable section
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in

lemma ranksPaid (p:Params){r:ℕ}(r2:2≤r)(rn:r<(p.n:ℕ))(n5:5≤(p.n:ℕ))(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)
    (cm:16/5≤(p.R/p.γ)^2)(_prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    (c≤64 ∨ c≤S ∨ n≤S) → log n<S → max (term p r ((p.n:ℕ)-r)) (SeparableLogisticHotBudget.term p r ((p.n:ℕ)-r))≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n c S cu high
  let H:=1/sqrt p.ε
  let H₀:=max n H
  let g₀:=p.γ/(2*p.R)
  let Z:=H₀/(128*log (16*H₀))
  let X:=max 1 Z
  let G:=X^(min 1 (g₀*sqrt (log X))/2^30)
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have n3:(p.n:ℕ)≠3:=by omega
  have n2:(p.n:ℕ)≠2:=by omega
  have rc:3/2≤p.R/p.γ:=by by_contra! h;nlinarith only [mul_self_lt_mul_self (div_pos rp gp).le h,cm]
  have na:¬7*p.R≤10*p.γ:=by have h:=(le_div_iff₀ gp).mp rc;linarith only [h,gp]
  have hp:0<H:=div_pos one_pos (sqrt_pos.mpr ep)
  have lH:2*log H=12*S+log n:=by
    dsimp only [H,S]
    rw [one_div,log_inv,log_sqrt ep.le,one_div,log_inv,log_mul np.ne' ep.ne'];ring
  have nl:=log_nonneg (show 1≤n by linarith only [nr])
  have large:log n<log H:=by linarith only [lH,high,nl]
  have nH:n<H:=(log_lt_log_iff np hp).mp large
  have h1:1≤H:=by linarith only [nH,nr]
  have hh:H₀=H:=max_eq_right nH.le
  have lh:=log_nonneg h1
  have den:1≤128*log (16*H₀):=by
    rw [hh,log_mul (by norm_num) hp.ne',show log 16=4*log 2 by rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num]
    linarith only [lh,log_two_gt_d9]
  have xH:X≤H:=by
    apply max_le h1
    change H₀/(128*log (16*H₀))≤H
    exact (div_le_self (by rw [hh];exact hp.le) den).trans hh.le
  have x1:1≤X:=le_max_left ..
  have Gcap:G≤sqrt H:=by
    have z:min 1 (g₀*sqrt (log X))/2^30≤1/2:=by
      norm_num only [show (2:ℝ)^30=1073741824 by norm_num]
      linarith only [min_le_left 1 (g₀*sqrt (log X))]
    exact (rpow_le_rpow_of_exponent_le x1 z).trans (by rw [←sqrt_eq_rpow];exact sqrt_le_sqrt xH)
  have shadow:¬H₀≤n*G:=by
    intro h
    have cap:H≤n*sqrt H:=(show H≤n*G by simpa only [hh] using h).trans (mul_le_mul_of_nonneg_left Gcap np.le)
    have hlog:=log_le_log hp cap
    rw [log_mul np.ne' (sqrt_pos.mpr hp).ne',log_sqrt hp.le] at hlog
    linarith only [hlog,high,lH,nl]
  have noDense:¬(128*(1+log H)≤n ∧ n≤H ∧ 2^76*(1+log H)^3≤c):=by
    intro h
    have q:=one_le_pow₀ (by linarith only [lh]:1≤1+log H) (n:=3)
    have q1:=le_self_pow₀ (by linarith only [lh]:1≤1+log H) (by decide : (3:ℕ)≠0)
    have z:=h.2.2
    norm_num only [show (2:ℝ)^76=75557863725914323419136 by norm_num] at z
    rcases cu with low|deep|sizes
    · linarith only [q,z,low]
    · linarith only [q,q1,z,deep,lH,nl]
    · linarith only [h.1,sizes,lH,nl,lh]
  have mem:r-2∈Finset.range ((p.n:ℕ)-2):=by rw [Finset.mem_range];omega
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  rw [ite_eq_right (fun ht=>n3 ht.1),ite_eq_right noDense,ite_eq_right shadow,ite_eq_right (fun ht=>n3 ht.1),ite_eq_right n2,ite_eq_right na]
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (Finset.le_sup (b:=r-2) (f:=_) mem)
  apply le_trans _ (le_max_right ..)
  simp only [term,SeparableLogisticHotBudget.term,show r-2+2=r by omega,show ∀ a:ℕ,max 1 a-1=a-1 from fun _=>by omega]
  exact le_rfl

lemma accessibleRank (p:Params){r:ℕ}(r2:2≤r)(rn:r<(p.n:ℕ))(n5:5≤(p.n:ℕ))(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)
    (cm:16/5≤(p.R/p.γ)^2)(_prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    (c≤64 ∨ c≤S) → log n<S → term p r ((p.n:ℕ)-r)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n c S cu high
  exact (le_max_left ..).trans (ranksPaid p r2 rn n5 rp gp ep cm _prec (cu.imp_right Or.inl) high)

lemma accessible (p:Params)(n5:5≤(p.n:ℕ))(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)
    (cm:16/5≤(p.R/p.γ)^2)(cu:(p.R/p.γ)^2≤64)(_prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let S:=log (1/(n*p.ε))/12
    log n<S → term p 2 ((p.n:ℕ)-2)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n S high
  exact accessibleRank p (r:=2) (by omega) (by omega) n5 rp gp ep cm _prec (Or.inl cu) high

end
end LongTails.Proofs.SeparableLogisticDimer.Pair
