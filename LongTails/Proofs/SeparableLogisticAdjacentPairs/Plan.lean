import LongTails.Proofs.SeparableLogisticAdjacentPairs.Calendar
import LongTails.Proofs.SeparableLogisticAdjacentPairs.Geometry
import LongTails.Proofs.SeparableLogisticAdjacentPairs.Resources
import LongTails.Proofs.SeparableLogisticExactCalendar.Budget

open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticExactCalendar
namespace LongTails.Proofs.SeparableLogisticAdjacentPairs
noncomputable section

lemma plan {p:Params} {b d T:ℕ} {c:ℝ} (ep:0<p.ε) (hb:64≤b)
    (room:2*(d+1)<(p.n:ℕ)) (bc:(b:ℝ)*(p.n:ℝ)≤c)
    (fit:1+(1+2*((2*(d+1):ℕ):ℝ)/(((p.n:ℕ)-2*(d+1):ℕ):ℝ))^2≤c)
    (fund:Tariff.fee p.n b d c≤log (1/((p.n:ℝ)*p.ε))) (lim:T≤b^d):
    Nonempty (Paired.Plan p (2*(d+1)) ((p.n:ℕ)-2*(d+1)) T c):=by
  let m:=d+1
  let r:=2*m
  let N:=(p.n:ℕ)-r
  let tag:=LongTails.Proofs.SeparableLogisticPairedClock.index r m rfl
  have rr:2≤r:=by dsimp [r,m];omega
  have mp:0<m:=Nat.zero_lt_succ _
  change r<(p.n:ℕ) at room
  have hn:r+N=(p.n:ℕ):=by dsimp [N];omega
  have one:1≤N:=by dsimp [N];omega
  have rle:(r:ℝ)≤(p.n:ℝ):=by exact_mod_cast room.le
  have br:64≤(b:ℝ):=by exact_mod_cast hb
  have bp:0<(b:ℝ):=by linarith only [br]
  have n1:1≤(p.n:ℝ):=by exact_mod_cast p.n.pos
  have np:0<(p.n:ℝ):=by linarith only [n1]
  have bc':(b:ℝ)≤c:=(le_mul_of_one_le_right bp.le n1).trans bc
  have cp:0<c:=bp.trans_le bc'
  have rb:(b:ℝ)*r≤c:=(mul_le_mul_of_nonneg_left rle bp.le).trans bc
  have space:3*(r:ℝ)-1≤c:=by nlinarith only [rb,mul_le_mul_of_nonneg_right br (Nat.cast_nonneg r (α:=ℝ)),Nat.cast_nonneg r (α:=ℝ)]
  obtain ⟨net,strong,send⟩:=edges tag rr hb rb
  have atten:=Paired.attenuated net (ξ:=1/c) (by positivity) ((div_le_one cp).mpr (by linarith only [br,bc']))
  have qp:0<1-8/(b:ℝ):=(Tariff.core hb).1
  have qu:1-8/(b:ℝ)≤1:=sub_le_self _ (by positivity)
  have fu:1/(4*(b:ℝ))≤1:=(div_le_one (by positivity)).mpr (by linarith only [br])
  obtain ⟨key,hs⟩:=histories mp tag atten qp.le qu (by positivity) fu strong send (d*b) T
    (by simpa [m] using lim.trans (Tariff.box b d))
  let v (i:Fin r):ℝ:=if i=key then 1/(128*c) else 0
  have vn (i:Fin r):0≤v i:=by dsimp only [v];split <;> positivity
  obtain ⟨l,len,ok⟩:=hs v vn
  obtain ⟨dp,du,eu,paid⟩:=Tariff.generalPaid p.n.pos hb (by dsimp [r,m] at room;omega : d≤(p.n:ℕ))
    bc' (mul_pos np ep) fund
  refine ⟨⟨hn,rr,one,br.trans bc',space,fit,Tariff.reserve b d c,_,net,key,l,len,v,vn,?_,?_,dp,du,eu,?_⟩⟩
  · simp [v]
  · simpa [v,m,Tariff.reserve,div_eq_mul_inv] using ok
  · rw [len]
    exact (by exact_mod_cast lim : (T:ℝ)≤(b:ℝ)^d).trans paid

def offer (n:ℕ)(c E:ℝ):ℕ:=
  let b:=⌊c/(n:ℝ)⌋₊
  let h:=⌈2*(n:ℝ)/sqrt c⌉₊
  let d:=Tariff.rankAt ((n-h)/2-1) n b c E
  if 64≤b ∧ 0<d then b^d else 0

lemma rowFit {n d:ℕ}{c:ℝ}(np:0<(n:ℝ))(cp:0<c)(dp:0<d)
    (bound:d≤(n-⌈2*(n:ℝ)/sqrt c⌉₊)/2-1):
    let r:=2*(d+1)
    let N:=n-r
    r<n ∧ 1+(1+2*(r:ℝ)/(N:ℝ))^2≤c:=by
  intro r N
  let h:=⌈2*(n:ℝ)/sqrt c⌉₊
  have hp:0<h:=Nat.ceil_pos.mpr (div_pos (by positivity) (sqrt_pos.mpr cp))
  have room:r<n:=by dsimp only [r];omega
  have avail:h≤N:=by dsimp only [N,r];omega
  have posN:0<(N:ℝ):=by exact_mod_cast (hp.trans_le avail)
  have sum:(r:ℝ)+N=(n:ℝ):=by exact_mod_cast (show r+N=n by dsimp only [N];omega)
  have cost:2*(n:ℝ)/sqrt c≤(N:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr avail)
  have bud:2*(n:ℝ)/N≤sqrt c:=(div_le_iff₀ posN).mpr (by linarith only [(div_le_iff₀ (sqrt_pos.mpr cp)).mp cost,mul_comm (N:ℝ) (sqrt c)])
  have x:0≤(r:ℝ):=Nat.cast_nonneg _
  have neg:0≤(r:ℝ)/(N:ℝ):=div_nonneg x posN.le
  have eq:2*(n:ℝ)/N=2+2*((r:ℝ)/N):=by rw [←sum];field_simp;ring
  have fit:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c:=by
    have u:=mul_self_le_mul_self (div_nonneg (by positivity) posN.le) bud
    rw [eq,←sq,Real.mul_self_sqrt cp.le] at u
    rw [mul_div_assoc]
    nlinarith only [u,neg]
  exact ⟨room,fit⟩

lemma selected {p:Params} (P:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    {T:ℕ} (lim:T≤offer p.n ((p.R/p.γ)^2) ((p.n:ℝ)*p.ε)) (η:ℝ) (ηp:0<η):
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
  by_cases z:T=0
  · subst T;exact ⟨P,by simpa only [Function.iterate_zero_apply,loss_zero] using eu⟩
  let n:ℕ:=p.n
  let c:=(p.R/p.γ)^2
  let E:=(p.n:ℝ)*p.ε
  let b:=⌊c/(n:ℝ)⌋₊
  let h:=⌈2*(n:ℝ)/sqrt c⌉₊
  let d:=Tariff.rankAt ((n-h)/2-1) n b c E
  change T≤(if 64≤b ∧ 0<d then b^d else 0) at lim
  split at lim
  next gates =>
    obtain ⟨bb,dp⟩:=gates
    have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
    have np:0<(n:ℝ):=by exact_mod_cast p.n.pos
    have bound:d≤(n-h)/2-1:=min_le_left ..
    obtain ⟨room,fit⟩:=rowFit np cp dp bound
    have bc:(b:ℝ)*n≤c:=(le_div_iff₀ np).mp (Nat.floor_le (div_nonneg cp.le np.le))
    obtain ⟨F⟩:=plan (p:=p) ep bb room bc fit (Tariff.affordable (by omega:1≤b) dp) lim
    obtain ⟨D,fail⟩:=F.hard P rp gp ep eu η ηp
    exact ⟨D,fail T le_rfl⟩
  next => omega
end
end LongTails.Proofs.SeparableLogisticAdjacentPairs
