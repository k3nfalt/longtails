import LongTails.Proofs.SeparableLogisticThreeSampleBudget

namespace LongTails.Proofs.SeparableLogisticThreeSampleFar

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma hard {p:Params} (I:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    (hn:(p.n:ℕ)=3) {c F η:ℝ} (cg:c=(p.R/p.γ)^2) (big:33/4+1/10^6≤c)
    (cp:0<c) (fp:0<F) (scale:p.ε*(c*F)^2=1) (large:16384≤log F) (room:log c≤F)
    (rate:0<η) (t:ℕ) (cost:(t:ℝ)≤c^2*log F/10^52):
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  let L:=log (1/p.ε)
  have eq:1/p.ε=(c*F)^2:=(div_eq_iff ep.ne').mpr (by linarith only [scale])
  have l:L=2*(log c+log F):=by dsimp only [L];rw [eq,log_pow,log_mul cp.ne' fp.ne',Nat.cast_ofNat]
  have lc:0≤log c:=log_nonneg (by linarith only [big])
  have ll:16384≤L:=by linarith only [large,lc,l]
  have q:L≤4*F:=by linarith only [l,room,log_le_sub_one_of_pos fp]
  have low:log L≤log F+4:=by
    have b:=log_le_log (by linarith only [ll]:0<L) q;rw [log_mul (by norm_num) fp.ne'] at b
    linarith only [b,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
  have r:2*log c+log L+320≤L:=by linarith only [l,low,large]
  apply SeparableLogisticThreeSampleBudget.hard I rp gp ep eu hn (cg ▸ big) ll (cg ▸ r) rate t
  apply Nat.le_floor
  change (t:ℝ)≤((p.R/p.γ)^2)^2*min L (256*(L-2*log ((p.R/p.γ)^2)-log L))/2^80
  rw [←cg]
  have m:log F≤min L (256*(L-2*log c-log L)):=le_min (by linarith only [l,lc,large]) (by linarith only [l,low,large])
  nlinarith only [cost,mul_le_mul_of_nonneg_left m (sq_nonneg c),mul_nonneg (sq_nonneg c) (show 0≤log F by linarith only [large])]

end LongTails.Proofs.SeparableLogisticThreeSampleFar
