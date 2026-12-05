import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PriceChoice
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Parameters

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

lemma nativePrice {n c ε:ℝ} (h:Inputs n c ε) :
    let L:=span n ε
    let s:=level c
    let q:=bits c
    let r:=(s:ℝ)+1
    let M:=unitPrice n c ε
    let R:=128*L/(r*q)
    let δ:=1/(2*Real.sqrt (Real.log R))
    let u:=PrefixPrice.exponent R δ
    1<R ∧ 0<δ ∧ δ≤1/4 ∧
    (2/δ+1)*(131072*max n (2*c/ε)*c)^u*R^c≤L^33*M^s := by
  intro L s q r M R δ u
  obtain ⟨np,cp,ep,lp,l1,_,ln,le⟩:=accuracy h
  obtain ⟨s125,sc,cs,q6,qc,lq⟩:=rankFacts h.margin
  have cm:128≤c:=h.margin
  have ns:=h.samples
  change (s:ℝ)+3≤c at sc
  change c<(s:ℝ)+4 at cs
  change (q:ℝ)≤c at qc
  change Real.log n≤L+1 at ln
  change -Real.log ε≤2*L+2 at le
  have grow:c≤Real.log L:=h.growing
  have root:=Real.sqrt_pos.mpr lp
  have hs:=Real.sq_sqrt lp.le
  obtain ⟨size,big⟩:=bigCosts h.margin lp h.growing
  change 2^18*c^2≤Real.sqrt L at size
  change 2^18*c^2≤L at big
  have qr:(1:ℝ)≤q:=by exact_mod_cast (show 1≤q by dsimp only [q] at *;omega)
  have r1:1≤r:=by dsimp only [r];linarith only [Nat.cast_nonneg (α:=ℝ) s]
  have rc:r≤c:=by dsimp only [r];linarith
  have rr:=zero_lt_one.trans_le r1
  have qp:=zero_lt_one.trans_le qr
  have rq:0<r*(q:ℝ):=mul_pos rr qp
  have rq1:=one_le_mul_of_one_le_of_one_le r1 qr
  have rq2:r*(q:ℝ)≤c^2:=by simpa only [pow_two] using mul_le_mul rc qc qp.le cp.le
  have Rid:R*(r*q)=128*L:=div_mul_cancel₀ _ rq.ne'
  have Mid:M*(2^16*r*q)=L:=div_mul_cancel₀ _ (by positivity)
  have mpos:0<M:=div_pos lp (by positivity)
  have rp:0<R:=div_pos (by positivity) rq
  have eq:R=2^23*M:=by apply (mul_right_cancel₀ rq.ne');nlinarith only [Rid,Mid]
  have m4:4≤M:=by
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_right bad (show 0<2^16*r*(q:ℝ) by positivity),Mid,big,rq2]
  have ml:M≤L:=by nlinarith only [Mid,mul_le_mul_of_nonneg_left rq1 mpos.le,mpos.le]
  have minR:Real.sqrt L≤R:=by
    apply (le_div_iff₀ rq).mpr
    have ub:r*q≤Real.sqrt L:=by nlinarith only [rq2,size,sq_nonneg c]
    nlinarith only [mul_le_mul_of_nonneg_left ub root.le,hs,lp]
  have logR:c/2≤Real.log R:=by
    have z:=Real.log_le_log root minR
    rw [Real.log_sqrt lp.le] at z;linarith
  have R16:16≤R:=by linarith only [eq,m4]
  have Rlog:16≤Real.log R:=by linarith only [logR,cm]
  have qpow:(2:ℝ)^q≤r:=by
    dsimp only [r]
    exact_mod_cast (show 2^q≤s+1 from Nat.pow_log_le_self 2 (by omega : s+1≠0))
  have logq:(q:ℝ)*Real.log 2≤Real.log (2*Real.log R):=by
    have atmost:(2:ℝ)^q≤2*Real.log R:=by linarith only [qpow,logR,rc]
    have z:=Real.log_le_log (by positivity : 0<(2:ℝ)^q) atmost
    rwa [Real.log_pow] at z
  obtain ⟨dp,ds,ub⟩:=PrefixPrice.sectorTune qp R16 Rlog (by linarith only [qc,logR]) logq
  change 0<δ at dp
  change δ≤1/4 at ds
  change u≤128/(R*q) at ub
  have uL:u*L≤c:=by
    rw [le_div_iff₀ (mul_pos rp qp)] at ub
    have h1:=mul_le_mul_of_nonneg_right ub rr.le
    nlinarith only [h1,congrArg (fun x:ℝ=>u*x) Rid,rc]
  let A:=131072*max n (2*c/ε)*c
  have Apos:0<A:=by dsimp only [A];positivity
  have cL:c≤L:=by nlinarith only [big,cm,sq_nonneg (c-1)]
  have lgA:Real.log A≤5*L:=by
    have maxpos:0<max n (2*c/ε):=np.trans_le (le_max_left ..)
    dsimp only [A]
    rw [Real.log_mul (mul_pos (by norm_num) maxpos).ne' cp.ne',Real.log_mul (by norm_num) maxpos.ne',
      show (131072:ℝ)=2^17 by norm_num,Real.log_pow]
    push_cast
    rcases le_total n (2*c/ε) with low|high
    · rw [max_eq_right low, Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num) cp.ne']
      nlinarith only [le,Real.log_le_sub_one_of_pos cp,cL,big,cm,Real.log_two_lt_d9,sq_nonneg (c-1)]
    · rw [max_eq_left high];linarith only [ln,Real.log_le_sub_one_of_pos cp,cL,cm,Real.log_two_lt_d9]
  have u0:0≤u:=(PrefixPrice.tune (by linarith : 1<R) dp ds).1
  have alg:u*Real.log A≤5*c:=by nlinarith only [mul_le_mul_of_nonneg_left lgA u0,uL]
  have lM:=Real.log_nonneg (show 1≤M by linarith)
  have lML:=Real.log_le_log mpos ml
  have priceR:c*Real.log R≤(s:ℝ)*Real.log M+25*Real.log L:=by
    rw [eq,Real.log_mul (by norm_num) mpos.ne',Real.log_pow];push_cast
    nlinarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le cp.le,
      mul_le_mul_of_nonneg_right cs.le lM,lML,grow]
  let t:=Real.sqrt (Real.log R)
  have tp:0<t:=Real.sqrt_pos.mpr (by linarith only [Rlog])
  have ts:t^2=Real.log R:=Real.sq_sqrt (by linarith only [Rlog])
  have rtop:R≤128*L:=by nlinarith only [Rid,mul_le_mul_of_nonneg_left rq1 rp.le]
  have lf:Real.log R≤L:=by
    have z:=Real.log_le_log rp rtop
    rw [Real.log_mul (by norm_num) lp.ne',show (128:ℝ)=2^7 by norm_num,Real.log_pow] at z
    have e:=Real.log_le_sub_one_of_pos root
    rw [Real.log_sqrt lp.le] at e
    push_cast at z
    nlinarith only [z,e,hs,sq_nonneg (Real.sqrt L-2),size,cm,sq_nonneg (c-1),Real.log_two_lt_d9]
  have pre:2/δ+1≤L:=by
    change 2/(1/(2*t))+1≤L
    rw [div_div_eq_mul_div,div_one];nlinarith only [lf,ts,sq_nonneg (t-4),logR,cm]
  have prem:=Real.log_le_log (by positivity : 0<2/δ+1) pre
  refine ⟨by linarith,dp,ds,?_⟩
  change (2/δ+1)*A^u*R^c≤L^33*M^s
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow Apos,Real.log_rpow rp,
    Real.log_pow,Real.log_pow]
  push_cast
  linarith only [prem,alg,priceR,grow,cm]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticContactStep

noncomputable def lower (n c ε:ℝ):ℕ:=
  max ⌊n*c/2^143⌋₊ ⌊(unitPrice n c ε)^(level c)⌋₊

lemma upperCount {p:Params} (h:Inputs p.n ((p.R/p.γ)^2) p.ε) :
    let n:=(p.n:ℝ)
    let c:=(p.R/p.γ)^2
    let L:=span n p.ε
    let M:=unitPrice n c p.ε
    (count p:ℝ)≤2^35*(1+n*c+L^33*M^(level c))+1 := by
  intro n c L M
  obtain ⟨np,cp,ep,lp,_,_,_,_⟩:=accuracy h
  have cm:128≤c:=h.margin
  have ns:10*c≤n:=h.samples
  let r:=(level c:ℝ)+1
  let R:=128*L/(r*(bits c:ℝ))
  let δ:=1/(2*Real.sqrt (Real.log R))
  let u:=PrefixPrice.exponent R δ
  obtain ⟨rr,dp,ds,price⟩:=nativePrice h
  change 1<R at rr
  change 0<δ at dp
  change δ≤1/4 at ds
  obtain ⟨up,flat,pivot⟩:=PrefixPrice.tune rr dp ds
  have enough: c/(scale n c p.ε*p.ε)≤L^33*M^(level c) :=
    (PrefixPrice.duration (by linarith only [ns,cm] : 1≤n) (by linarith only [cm] : 1≤c) ep
      dp ds rr.le up flat pivot).trans price
  have z:0≤scale n c p.ε:=by unfold scale;positivity
  have K:=Nat.ceil_lt_add_one (show 0≤34359738368*(1+n*c+c/(scale n c p.ε*p.ε)) by positivity)
  change (⌈34359738368*(1+n*c+c/(scale n c p.ε*p.ε))⌉₊:ℝ)≤_
  linarith only [enough,K]

lemma ratio {p:Params} (h:Inputs p.n ((p.R/p.γ)^2) p.ε) :
    let n:=(p.n:ℝ)
    let c:=(p.R/p.γ)^2
    let L:=span n p.ε
    (count p:ℝ) ≤ 2^180*L^33*((lower n c p.ε:ℝ)+1) := by
  intro n c L
  obtain ⟨np,cp,_,lp,l1,_,_,_⟩:=accuracy h
  let v:=(unitPrice n c p.ε)^(level c)
  let t:ℝ:=lower n c p.ε
  have n0:0≤t:=Nat.cast_nonneg _
  have a:⌊n*c/2^143⌋₊≤lower n c p.ε:=le_max_left ..
  have b:⌊v⌋₊≤lower n c p.ε:=le_max_right ..
  have low:n*c/2^143<t+1:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr a) le_rfl)
  have rank:v<t+1:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr b) le_rfl)
  rw [div_lt_iff₀ (by norm_num)] at low
  have pow1:1≤L^33:=one_le_pow₀ l1
  have hi:=upperCount h
  change (count p:ℝ)≤2^35*(1+n*c+L^33*v)+1 at hi
  nlinarith only [hi,low, mul_le_mul_of_nonneg_left rank.le (show 0≤L^33 by positivity),
    mul_le_mul_of_nonneg_right pow1 (show 0≤t+1 by linarith),n0]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
