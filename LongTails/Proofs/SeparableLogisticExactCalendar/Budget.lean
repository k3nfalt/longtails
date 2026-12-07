import LongTails.Proofs.SeparableLogisticExactCalendar.Allowance
import LongTails.Proofs.SeparableLogisticExactCalendar.Paired
open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticPairedClock
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired
noncomputable section
def offer (n m : ℕ) (c ε : ℝ) : ℕ :=
  let r := 2*m
  let N := n-r
  if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((n:ℝ)+r)/(N:ℝ))^2≤c then rate n r m c ε else 0

structure Plan (p:Params) (r N T:ℕ) (c:ℝ) where
  n_eq:r+N=(p.n:ℕ)
  core:2≤r
  helpers:1≤N
  price:64≤c
  space:3*(r:ℝ)-1≤c
  fit:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c
  δ:ℝ
  G:Matrix (Fin r) (Fin r) ℝ
  net:LongTails.Proofs.SeparableLogisticObtuse.Network G (1/c) (2*(r:ℝ)/c)
  key:Fin r
  l:List (Fin r)
  len:l.length=T
  v:Fin r→ℝ
  nonneg:∀i,0≤v i
  mass:∑i,v i≤1/(128*c)
  schedule:LongTails.Proofs.SeparableLogisticObtuse.pivots (mild (1/c) G) δ l v
  positive:0<δ
  bounded:δ≤1
  accuracy:(p.n:ℝ)*p.ε≤1/8192
  cost:(l.length:ℝ)≤δ/(32768*((p.n:ℝ)*p.ε)*log (64*(p.n:ℝ)*c^2/δ))

lemma fundedPlan {p:Params} {m T:ℕ} (ep:0<p.ε) (mp:0<m) (room:2*m<(p.n:ℕ)) (pos:0<T)
    (cap:T≤offer p.n m ((p.R/p.γ)^2) p.ε):
    Nonempty (Plan p (2*m) ((p.n:ℕ)-2*m) T ((p.R/p.γ)^2)):=by
  let c:=(p.R/p.γ)^2
  let r:=2*m
  let N:=(p.n:ℕ)-r
  change T≤(if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c then rate p.n r m c p.ε else 0) at cap
  split at cap
  next yes =>
    obtain ⟨geo,fit'⟩:=yes
    have cc:64≤c:=(le_max_left ..).trans geo
    have cp:0<c:=by linarith only [cc]
    have space:3*(r:ℝ)-1≤c:=(le_max_right ..).trans geo
    change r<(p.n:ℕ) at room
    have hn:r+N=(p.n:ℕ):=by dsimp only [N];omega
    have hN:1≤N:=by omega
    have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
    have eqN:(r:ℝ)+(N:ℝ)=(p.n:ℝ):=by exact_mod_cast hn
    have fit:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c:=by
      rw [←eqN] at fit'
      convert fit' using 1;field_simp;ring
    have rank:2≤r:=by dsimp only [r];omega
    have rankR:2≤(r:ℝ):=by exact_mod_cast rank
    obtain ⟨b,dp,upper,money,key,l,len,piv⟩:=realize (r:=r) rfl mp space cc cap
    let δ:=((1-1/c)*(1-(3*(r:ℝ)-2)/c))^b*((1-1/c)/c)^(r-1)/(128*c)
    change 0<δ at dp
    change δ≤1/(128*c) at upper
    have d1:δ≤1:=upper.trans ((div_le_one (by positivity)).mpr (by linarith))
    have nn:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
    have one:1≤(p.n:ℝ):=by exact_mod_cast p.n.pos
    have cost:0<log (64*(p.n:ℝ)*c^2/δ):=by
      apply log_pos;rw [lt_div_iff₀ dp];nlinarith only [mul_le_mul one (show 1≤c^2 by exact one_le_pow₀ (by linarith)) zero_le_one nn.le,d1]
    have realCap:(l.length:ℝ)≤δ/(32768*((p.n:ℝ)*p.ε)*log (64*(p.n:ℝ)*c^2/δ)):=by
      rw [len];exact (Nat.cast_le.mpr money).trans (Nat.floor_le (by positivity))
    have large:2≤64*(p.n:ℝ)*c^2/δ:=(le_div_iff₀ dp).mpr (by
      nlinarith only [mul_le_mul one (show 1≤c^2 by exact one_le_pow₀ (by linarith)) zero_le_one nn.le,d1])
    have half:(1:ℝ)/2≤log (64*(p.n:ℝ)*c^2/δ):=by linarith only [Real.log_le_log (by norm_num) large,Real.log_two_gt_d9]
    have ticks:(1:ℝ)≤l.length:=by exact_mod_cast (show 1≤l.length by omega)
    have bill:=(le_div_iff₀ (show 0<32768*((p.n:ℝ)*p.ε)*log (64*(p.n:ℝ)*c^2/δ) by positivity)).mp (ticks.trans realCap)
    have small:(p.n:ℝ)*p.ε≤1/8192:=by nlinarith only [bill,d1,mul_le_mul_of_nonneg_left half (mul_pos nn ep).le]
    let other:=mate r m rfl
    have net:=Geometry.system other (involutive r m rfl) (different r m rfl) rankR space
    exact ⟨⟨hn,rank,hN,cc,space,fit,δ,Geometry.points other c,net,key,l,len,_,
      (fun i=>by split <;> positivity),(by simp [c]),piv,dp,d1,small,realCap⟩⟩
  next => omega

lemma Plan.hard {p:Params} {r N T:ℕ} (F:Plan p r N T ((p.R/p.γ)^2)) (P:Instance p)
    (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2) (η:ℝ) (ηp:0<η):
    ∃D:Instance p,∀j≤T,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0):=by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have actual:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];field_simp
  rw [←actual,←F.len]
  exact LongTails.Proofs.SeparableLogisticExactCalendar.paid F.n_eq F.core F.helpers (g:=g) (div_pos gp rp) (by dsimp only [g];field_simp)
    F.price F.space F.fit (by dsimp only [g];field_simp) rp ep eu F.G F.net F.key F.l F.v
    F.nonneg F.mass F.schedule F.positive F.bounded F.accuracy F.cost ⟨P⟩ B (by dsimp only [B];positivity)

lemma atCount {p : Params} (P : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<log 2) {m T : ℕ} (mp : 0<m) (room : 2*m<(p.n:ℕ))
    (cap : T≤offer p.n m ((p.R/p.γ)^2) p.ε) (η : ℝ) (ηp : 0<η) :
    ∃D:Instance p,∀j≤T,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0):=by
  by_cases zero:T=0
  · subst T;exact ⟨P,fun j hj=>by simpa only [Nat.eq_zero_of_le_zero hj,Function.iterate_zero_apply,loss_zero] using eu⟩
  obtain ⟨F⟩:=fundedPlan ep mp room (by omega : 0<T) cap
  exact F.hard P rp gp ep eu η ηp

lemma selected {p:Params}(P:Instance p)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<log 2)
    {T:ℕ}(cap:T≤(Finset.range (((p.n:ℕ)-1)/2)).sup (fun j=>offer p.n (j+1) ((p.R/p.γ)^2) p.ε))(η:ℝ)(ηp:0<η):
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
  by_cases t:0<T
  · obtain ⟨j,mem,le⟩:=(Finset.le_sup_iff (show ⊥<T from t)).mp cap
    have jn:=Finset.mem_range.mp mem
    obtain ⟨D,fail⟩:=atCount P rp gp ep eu (by omega : 0<j+1) (by omega) le η ηp
    exact ⟨D,fail T le_rfl⟩
  · obtain rfl:T=0:=by omega
    exact ⟨P,by simpa only [Function.iterate_zero_apply,loss_zero] using eu⟩
end
end LongTails.Proofs.SeparableLogisticExactCalendar.Paired
