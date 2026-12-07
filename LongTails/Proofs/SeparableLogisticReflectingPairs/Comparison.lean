import LongTails.Proofs.SeparableLogisticReflectingPairs.Execution
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Comparison
import LongTails.Proofs.SeparableLogisticIsotonic.Balance

open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Proofs.SeparableLogisticIsotonic
namespace LongTails.Proofs.SeparableLogisticReflectingPairs

lemma scalarUpper (p:Params) (ep:0<p.ε) (c1:1≤(p.R/p.γ)^2) (prec:(p.n:ℝ)*p.ε≤1):
    sqrt ((p.n:ℝ)*p.ε)*(1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))≤
      2^46*(p.n:ℝ)*(p.R/p.γ)^2:=by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let δ:=sqrt (n*p.ε)
  let h:=scale n c p.ε
  have n1:1≤n:=by dsimp only [n];exact_mod_cast p.n.pos
  have np:0<n:=zero_lt_one.trans_le n1
  change 1≤c at c1
  have cp:0<c:=zero_lt_one.trans_le c1
  have dp:0<δ:=sqrt_pos.mpr (mul_pos np ep)
  have sq:δ^2=n*p.ε:=sq_sqrt (mul_pos np ep).le
  have d1:δ≤1:=by nlinarith only [sq,prec,dp.le]
  obtain ⟨hn,fund,_⟩:=Balance.crossing n1 c1 ep
  change n≤h at hn
  change c≤h*p.ε*(LogisticRenewal.Thermal.envelope (131072*h) c:ℝ) at fund
  have hp:=np.trans_le hn
  have rate:=Balance.cap (A:=131072*h) (C:=c) (by positivity)
  have hc:c≤(131072*h^2*p.ε)*c:=by
    nlinarith only [fund,mul_le_mul_of_nonneg_left rate (mul_pos hp ep).le]
  have heat:1≤131072*h^2*p.ε:=(le_of_mul_le_mul_right (a:=c) (by simpa using hc) cp)
  have size:n*p.ε≤n^2*p.ε:=by nlinarith only [mul_nonneg (mul_nonneg np.le ep.le) (sub_nonneg.mpr n1)]
  have big:=mul_le_mul_of_nonneg_right heat (show 0≤n^2*p.ε by positivity)
  have dsmall:δ≤512*n*h*p.ε:=by
    apply (sq_le_sq₀ dp.le (by positivity)).mp
    nlinarith only [sq,size,big,mul_nonneg (sq_nonneg (n*h)) (sq_nonneg p.ε)]
  have dt:δ*(c/(h*p.ε))≤512*n*c:=by
    rw [←mul_div_assoc,div_le_iff₀ (mul_pos hp ep)]
    nlinarith only [mul_le_mul_of_nonneg_right dsmall cp.le]
  have top:0≤34359738368*(1+n*c+c/(h*p.ε)):=by positivity
  have lim:=Nat.cast_le (α:=ℝ).mpr (HighPrecision.publicUpper p)
  change (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤(⌈34359738368*(1+n*c+c/(h*p.ε))⌉₊:ℝ) at lim
  have bound:=mul_le_mul_of_nonneg_left (lim.trans (Nat.ceil_lt_add_one top).le) dp.le
  have nc:1≤n*c:=one_le_mul_of_one_le_of_one_le n1 c1
  change δ*(1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))≤2^46*n*c
  nlinarith only [bound,dt,mul_le_mul_of_nonneg_right d1 (mul_pos np cp).le,d1,nc]

lemma publicOffer (p:Params):offer p.n ((p.R/p.γ)^2) ((p.n:ℝ)*p.ε)≤
    SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  iterate 7 apply le_trans _ (le_max_right ..)
  simp only [offer,count,gain,PriorityStock.ratio,lossRate_formula,←pow_mul,Nat.floor_div_natCast,Nat.floor_natCast,le_refl]

lemma ratioBound (p:Params)(ep:0<p.ε):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let E:=(n:ℝ)*p.ε
    let h:=⌈2*(n:ℝ)/sqrt c⌉₊
    let d:=(n-h)/2-1
    let r:=2*(d+1)
    let δ:=sqrt E
    let u:=gain d δ
    let R:=PriorityStock.ratio u (lossRate r c)
    let L:=log (64*(n:ℝ)*c^2/δ)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    0<d → 16*(n:ℝ)≤c → E≤1/8192 →
    (1+U)/(1+D)≤2^61*n*c*max (c*r*R^d) L:=by
  intro n c E h d r δ u R L U D rank room prec
  have n1:1≤(n:ℝ):=by exact_mod_cast p.n.pos
  have np:0<(n:ℝ):=by linarith only [n1]
  have c1:1≤c:=by linarith only [room,n1]
  have cp:0<c:=zero_lt_one.trans_le c1
  have dp:0<δ:=sqrt_pos.mpr (mul_pos np ep)
  have r0:0<(r:ℝ):=by dsimp only [r];positivity
  have Rp:0<R:=by
    dsimp only [R,PriorityStock.ratio]
    exact sq_pos_of_pos (by positivity)
  let M:=max (c*r*R^d) L
  have mp:0<M:=(mul_pos (mul_pos cp r0) (pow_pos Rp d)).trans_le (le_max_left ..)
  have hd:=publicOffer p
  change (if 0<d ∧ 16*(n:ℝ)≤c ∧ E≤1/8192 then count n r d c E else 0)≤_ at hd
  rw [ite_eq_left ⟨rank,room,prec⟩] at hd
  change ⌊1/(32768*δ*M)⌋₊ ≤ _ at hd
  have lower:1/(32768*δ*M)≤1+D:=by
    have z:(⌊1/(32768*δ*M)⌋₊:ℝ)≤D:=Nat.cast_le.mpr hd
    linarith only [z,Nat.lt_floor_add_one (1/(32768*δ*M))]
  have bb:= (div_le_iff₀ (by positivity : 0<32768*δ*M)).mp lower
  have ub:=scalarUpper p ep c1 (by change E≤1;linarith only [prec])
  change δ*(1+U)≤2^46*(n:ℝ)*c at ub
  have dn:0<(1+D):=by dsimp only [D];positivity
  have a:0≤1+U:=by dsimp only [U];positivity
  apply (div_le_iff₀ dn).mpr
  calc
    _ ≤ (1+U)*((1+D)*(32768*δ*M)):=by simpa using mul_le_mul_of_nonneg_left bb a
    _ = (δ*(1+U))*(32768*M*(1+D)):=by ring
    _ ≤ (2^46*(n:ℝ)*c)*(32768*M*(1+D)):=mul_le_mul_of_nonneg_right ub (by positivity)
    _ = _:=by dsimp only [M];ring
end LongTails.Proofs.SeparableLogisticReflectingPairs
