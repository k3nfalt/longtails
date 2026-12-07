import LongTails.Proofs.SeparableLogisticExactCalendar.Band
import LongTails.Theorems.SeparableLogisticLossGDLowerBound
open Real LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired

lemma publicOffer (p:Params) {m:ℕ} (mp:0<m) (fit:2*m<(p.n:ℕ)):
    offer p.n m ((p.R/p.γ)^2) p.ε ≤ OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  let a j:=offer p.n (j+1) ((p.R/p.γ)^2) p.ε
  have mem:m-1∈Finset.range (((p.n:ℕ)-1)/2):=Finset.mem_range.mpr (by omega)
  have h:=Finset.le_sup (f:=a) mem
  simpa only [a,show m-1+1=m by omega,offer,rate,LongTails.Theorems.SeparableLogisticPairedClock.binom,
    ← Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast] using h

lemma band (p:Params)(large:64≤(p.n:ℕ))(ep:0<p.ε)
    (cl:(p.n:ℝ)^2≤(p.R/p.γ)^2)(cu:(p.R/p.γ)^2≤2*(p.n:ℝ)^2)
    (acc:(p.n:ℝ)*p.ε≤exp (-(p.n:ℝ)*(5*log (p.n:ℝ)/2+64*sqrt (log (p.n:ℝ))))):
    (p.n:ℕ)^(((p.n:ℕ)-4)/2-1)≤OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  let n:ℕ:=p.n
  let m:=(n-4)/2
  let r:=2*m
  let N:=n-r
  let c:=(p.R/p.γ)^2
  have four:4≤N:=by dsimp only [N,r,m,n];omega
  have fit:r<n:=by dsimp only [r,m,n];omega
  have mp:0<m:=by dsimp only [m,n];omega
  have x64:64≤(n:ℝ):=by exact_mod_cast large
  have rx:(r:ℝ)≤n:=by exact_mod_cast fit.le
  have N4:(4:ℝ)≤N:=by exact_mod_cast four
  have Np:0<(N:ℝ):=by linarith only [N4]
  have hr:((n:ℝ)+r)/(N:ℝ)≤(n:ℝ)/2:=by
    rw [div_le_iff₀ Np];nlinarith only [rx,mul_le_mul_of_nonneg_left N4 (Nat.cast_nonneg n (α:=ℝ))]
  have hn:0≤((n:ℝ)+r)/(N:ℝ):=by positivity
  change (n:ℝ)^2≤c at cl
  have lim:=mul_le_mul_of_nonneg_right x64 (Nat.cast_nonneg n (α:=ℝ))
  have geo:max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((n:ℝ)+r)/(N:ℝ))^2≤c:=by
    refine ⟨max_le (by nlinarith only [lim,cl,x64]) (by nlinarith only [rx,lim,cl,x64]),?_⟩
    nlinarith only [mul_self_le_mul_self hn hr,cl,lim,x64]
  apply le_trans _ (publicOffer p mp fit)
  change _≤(if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((n:ℝ)+r)/(N:ℝ))^2≤c then rate n r m c p.ε else 0)
  rw [ite_eq_left geo]
  exact bandRate (r:=r) rfl mp large fit.le (by dsimp only [r,m,n];omega) cl cu ep acc
end LongTails.Proofs.SeparableLogisticExactCalendar.Paired
