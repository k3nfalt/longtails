import Mathlib.Algebra.Order.Floor.Semifield
import LongTails.Proofs.SeparableLogisticPairedClock.Allowance
import LongTails.Proofs.SeparableLogisticPairedClock.Execution
namespace LongTails.Theorems.SeparableLogisticPairedClock

def binom (n k : ℕ) : ℕ := n.choose k

end LongTails.Theorems.SeparableLogisticPairedClock

open LongTails.Theorems.SeparableLogisticPairedClock
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticPairedClock
open Real
noncomputable section
def pairBudget (p:Params)(m:ℕ):ℕ:=
  let c:=(p.R/p.γ)^2
  let r:=2*m
  let N:=(p.n:ℕ)-r
  let S:=log (1/((p.n:ℝ)*p.ε))/12
  let E:=2*S-(r:ℝ)*log c-log 256
  if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c ∧ 0≤E then
    let ρ:=-log (1-(3*(r:ℝ)-2)/c)
    let b:=⌊E/ρ⌋₊
    let K:=⌈log c/ρ⌉₊
    let d:=r-1
    min (⌊exp S⌋₊-4) ⌊(binom (b+d) d:ℝ)/(K:ℝ)^(m-1)⌋₊
  else 0
lemma atBudget {p:Params}(P:Instance p)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<log 2)
    (m:ℕ)(mp:0<m)(room:2*m<(p.n:ℕ)){T:ℕ}(cap:T≤pairBudget p m)(η:ℝ)(ηp:0<η):
    ∃D:Instance p,∀j≤T,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0):=by
  let c:=(p.R/p.γ)^2
  let r:=2*m
  let N:=(p.n:ℕ)-r
  let S:=log (1/((p.n:ℝ)*p.ε))/12
  let Q:=exp S
  let q:=1-(3*(r:ℝ)-2)/c
  let ρ:=-log q
  let E:=2*S-(r:ℝ)*log c-log 256
  let b:=⌊E/ρ⌋₊
  let K:=⌈log c/ρ⌉₊
  change T ≤ if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c ∧ 0≤E then min (⌊Q⌋₊-4) ⌊(binom (b+(r-1)) (r-1):ℝ)/(K:ℝ)^(m-1)⌋₊ else 0 at cap
  split at cap
  next good=>
    obtain ⟨geo,fit',cash⟩:=good
    change r<(p.n:ℕ) at room
    have nr:r+N=(p.n:ℕ):=by dsimp only [N];omega
    have eqN:(r:ℝ)+(N:ℝ)=(p.n:ℝ):=by exact_mod_cast nr
    have Np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
    have fit:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c:=by
      rw [←eqN] at fit'
      convert fit' using 1;field_simp;ring
    have rank:2≤r:=by dsimp only [r];omega
    have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
    have budget:(r:ℝ)*log c+log 256≤2*S:=by dsimp only [E] at cash;linarith only [cash]
    obtain ⟨qp,q1,kp,weak,large,cQ,paid⟩:=calibrated rank (le_trans (le_max_right ..) geo) (le_trans (le_max_left ..) geo) budget
    change 0<K at kp
    change 1024≤Q at large
    have rt:4≤⌊Q⌋₊:=Nat.le_floor (by norm_cast;linarith only [large])
    have low:=cap.trans (min_le_left ..)
    have size:(T:ℝ)+4≤Q:=(show (T:ℝ)+4≤(⌊Q⌋₊:ℕ) by exact_mod_cast (show T+4≤⌊Q⌋₊ by omega)).trans (Nat.floor_le (by linarith only [large]))
    rw [←Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast] at cap
    have count:K^(m-1)*T≤(b+(r-1)).choose (r-1):=by
      rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le (pow_pos kp _)).mp (cap.trans (min_le_right ..))
    let other:=mate r m rfl
    have twice:Function.Involutive other:=involutive r m rfl
    have apart:∀i,other i≠i:=different r m rfl
    have rankR:2≤(r:ℝ):=by exact_mod_cast rank
    have space:3*(r:ℝ)-1≤c:=(le_max_right ..).trans geo
    have c64:64≤c:=(le_max_left ..).trans geo
    have cp:0<c:=by linarith only [c64]
    have net:=Geometry.system other twice apart rankR space
    have edge(i):Geometry.points other c i (other i)≤ -q:=(Geometry.points_mate other apart c i).le
    obtain ⟨key,words⟩:=histories (r:=r) (m:=m) rfl mp net edge K kp weak qp.le q1 ((div_le_one cp).mpr (by linarith only [c64])) b T count
    have risk:(p.n:ℝ)*p.ε*Q^12≤1:=by
      dsimp only [Q,S]
      rw [←exp_nat_mul,show ((12:ℕ):ℝ)*(log (1/((p.n:ℝ)*p.ε))/12)=log (1/((p.n:ℝ)*p.ε)) by push_cast;ring,
        exp_log (by positivity)]
      exact le_of_eq (by field_simp)
    let g:=p.γ/p.R
    let B:=η*p.R^2/(p.n:ℝ)
    have actual:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];field_simp
    rw [←actual]
    apply Geometry.paired (N:=N) (r:=r) (by dsimp only [N];omega) rank (by dsimp only [N];omega)
      other twice apart key (g:=g) (c:=c) (Q:=Q) (q:=q) (div_pos gp rp) (by dsimp only [c,g];field_simp)
      c64 space fit (by dsimp only [g];field_simp) rp ep eu large cQ risk size words paid B (by dsimp only [B];positivity)
  next =>
    refine ⟨P,?_⟩
    intro j h
    have eqj:j=0:=by omega
    simpa only [eqj,Function.iterate_zero_apply,loss_zero] using eu

lemma selected {p:Params}(P:Instance p)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<log 2)
    {T:ℕ}(cap:T≤(Finset.range ⌊(((p.n:ℕ)-1:ℕ):ℝ)/((2:ℕ):ℝ)⌋₊).sup (fun j=>pairBudget p (j+1)))(η:ℝ)(ηp:0<η):
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at cap
  by_cases t:0<T
  · obtain ⟨j,mem,le⟩:=(Finset.le_sup_iff (show ⊥<T from t)).mp cap
    have jn:=Finset.mem_range.mp mem
    obtain ⟨D,fail⟩:=atBudget P rp gp ep eu (j+1) (by omega) (by omega) le η ηp
    exact ⟨D,fail T le_rfl⟩
  · obtain rfl:T=0:=by omega
    exact ⟨P,by simpa only [Function.iterate_zero_apply,loss_zero] using eu⟩
end
end LongTails.Proofs.SeparableLogisticPairedClock
