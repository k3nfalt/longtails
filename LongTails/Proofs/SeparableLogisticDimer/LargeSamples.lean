import LongTails.Proofs.SeparableLogisticDimer.Exceptions
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

lemma sampleShape (p:Params)(ep:0<p.ε)(precision:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    64≤c → c≤n → log (1+U)≤42+2*log n+48*wanted c c S:=by
  intro n c S U cm nc
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=cp.trans_le nc
  have ll:=LongTails.Proofs.SeparableLogisticDimer.Sample.upper ep cm nc precision
  let L:=log (1/(2*n*p.ε))
  change log (1+U)≤42+2*log n+min (4*L) (c*(6+log (1+L/c))) at ll
  have relation:L=12*S-log 2:=by
    dsimp only [L,S]
    rw [show 1/(2*n*p.ε)=(1/(n*p.ε))/2 by ring,log_div (by positivity) (by norm_num)];ring
  change log (1+U)≤42+2*log n+48*wanted c c S
  have pp:0≤S:=by
    have n1:1≤n:=by linarith only [cm,nc]
    have eps:n*n*p.ε<1:=by convert precision using 1;dsimp only [n];ring
    have ne:n*p.ε≤1:=by nlinarith only [eps,mul_le_mul_of_nonneg_right n1 (show 0≤n*p.ε by positivity)]
    exact div_nonneg (log_nonneg ((one_le_div (by positivity)).mpr ne)) (by norm_num)
  have hL:L≤12*S:=by linarith only [relation,Real.log_two_gt_d9]
  have tt:=log_le_log (by have h:=log_nonneg (show 1≤1/(2*n*p.ε) by
                              apply (one_le_div (by positivity)).mpr
                              nlinarith only [precision,show 2*(n*p.ε)≤n*(n*p.ε) from mul_le_mul_of_nonneg_right (by linarith only [nc,cm]) (by positivity), show (p.n:ℝ)^2*p.ε=n*(n*p.ε) by dsimp only [n];ring]);change 0≤L at h;positivity : 0<1+L/c)
    (show 1+L/c≤1+12*S/c by linarith only [div_le_div_of_nonneg_right hL cp.le])
  have h:=min_le_min (by linarith only [hL]:4*L≤48*S) (mul_le_mul_of_nonneg_left (add_le_add_right tt 6) cp.le)
  linarith only [ll,h,largeU cm pp]

lemma samples (p:Params) (ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)
    (precision:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    64≤c → c≤n → ∀F:ℝ, D≤F →
    (1024≤c → 2048*(1+log (256*c))≤S → (horizon c c S:ℝ)≤F) →
    log (1+U)≤10^12*log (1+F):=by
  intro n c S U D cm nc F df new
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=cp.trans_le nc
  have n5:5≤(p.n:ℕ):=by
    have q5 : (5:ℝ)≤(p.n.val:ℝ) :=by change 5≤n;linarith only [cm,nc]
    exact_mod_cast q5
  have d1:1≤D:=by dsimp only [D];exact_mod_cast (Sample.floorOne p n5 ep precision (by linarith only [cm]))
  have f1:=d1.trans df
  have fg:log 2≤log (1+F):=log_le_log (by norm_num) (by linarith only [f1])
  have lg:log (F+5)≤3*log (1+F):=by
    have h:=log_le_log (by linarith only [f1]:0<F+5) (show F+5≤(1+F)^3 by nlinarith only [f1,mul_nonneg (by linarith only [f1]:0≤F-1) (sq_nonneg (F+1)),sq_nonneg (F-1)])
    rw [log_pow] at h;norm_num at h;exact h
  have d2:log (2+D)≤log (F+5):=log_le_log (by linarith only [d1]) (by linarith only [df])
  have d5:log (D+5)≤log (F+5):=log_le_log (by linarith only [d1]) (by linarith only [df])
  have nl:=Sample.sampleLog ep rp gp (by linarith only [cm]) precision
  change log n≤18000*log 2+log (2+D) at nl
  have upper:=sampleShape p ep precision cm nc
  change log (1+U)≤42+2*log n+48*wanted c c S at upper
  have lc:=log_le_log cp nc
  by_cases warm:2048*(1+log (256*c))≤S
  · have cash:1024*(1+log c)≤S:=by
      have l0:=log_nonneg (show 1≤c by linarith only [cm])
      have h:=log_le_log cp (by linarith only [cp]:c≤256*c)
      linarith only [l0,warm,h]
    by_cases big:1024≤c
    · have a:=gain big le_rfl warm
      have b:=log_le_log (by positivity : 0<(horizon c c S:ℝ)+5) (by linarith only [new big warm]:(horizon c c S:ℝ)+5≤F+5)
      linarith only [upper,a,b,lg,fg,nl,d2,log_two_gt_d9]
    · have z:=tinyWanted (S:=S) (u:=c) (by linarith only [cm]) le_rfl (lt_of_not_ge big).le (by linarith only [cash,log_nonneg (show 1≤c by linarith only [cm])])
      have rank:=oneRank p n5 cm cash
      change log (c*S)≤8+log (D+5) at rank
      linarith only [upper,z,rank,nl,d2,d5,lg,fg,log_two_gt_d9]
  · have cash:=lt_of_not_ge warm
    rw [log_mul (by norm_num) cp.ne',show log 256=8*log 2 by rw [show (256:ℝ)=2^8 by norm_num,log_pow];norm_num] at cash
    have h:wanted c c S≤S:=min_le_left ..
    linarith only [upper,h,cash,lc,nl,d2,lg,fg,log_two_gt_d9]
end
end LongTails.Proofs.SeparableLogisticDimer
