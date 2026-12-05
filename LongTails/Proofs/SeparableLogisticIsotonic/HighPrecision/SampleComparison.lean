import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleScale
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleEndpoint
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleExcess
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PriceInterval

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate

lemma physical {p:Params} {k b x:ℝ} (ep:0<p.ε) (num:(p.n:ℝ)=samples x)
    (accuracy:log (2/p.ε)=accuracyLog k x) (floor:128≤(p.R/p.γ)^2) (price:(p.R/p.γ)^2 ≤ inverseMargin k b x)
    (h:TournamentEstimate.ThermalInputs (lambda k x) (inverseMargin k b x))
    (size:max (10*inverseMargin k b x) (20*log (lambda k x))≤samples x) :
    let c:=(p.R/p.γ)^2
    let C:=inverseMargin k b x
    let n:=(p.n:ℝ)
    let L:=lambda k x
    let B:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    L=log (1/(2*n*p.ε)) ∧
      meanLog k b x=log (131072*max n (2*C/p.ε)*C)/C ∧
      max ⌊n*c/2^143⌋₊ (TournamentEstimate.adjusted L c)≤B := by
  intro c C n L B
  have np:0<n:=by rw [show n=samples x from num];exact exp_pos _
  have cm:128≤C:=h.margin
  have cp:0<C:=by linarith
  have logn:log n=exp x:=by rw [show n=samples x from num];exact log_exp _
  have paid:L=log (1/(2*n*p.ε)):=by
    dsimp only [L,lambda];rw [←accuracy,log_div (by norm_num) ep.ne',one_div,log_inv,log_mul (by positivity) ep.ne',log_mul (by norm_num) np.ne',logn];ring
  have v:1≤1/(2*n*p.ε):=by
    apply (Real.log_le_log_iff zero_lt_one (by positivity)).mp;rw [Real.log_one,←paid];exact h.positive.le
  have ne:n*p.ε≤1:=by rw [le_div_iff₀ (by positivity)] at v;nlinarith only [v]
  have cut:n≤2*C/p.ε:=by apply (le_div_iff₀ ep).mpr;linarith
  have eq:Real.log (131072*(max n (2*C/p.ε))*C)=17*Real.log 2+accuracyLog k x+2*Real.log C:=by
    rw [max_eq_right cut,show 2*C/p.ε=2/p.ε*C by ring,Real.log_mul (by positivity) cp.ne',
      Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) cp.ne',accuracy,
      show Real.log 131072=17*Real.log 2 by rw [show (131072:ℝ)=2^17 by norm_num,Real.log_pow];norm_num];ring
  refine ⟨paid,?_,?_⟩
  · rw [eq];dsimp only [meanLog,C];ring
  · apply TournamentEstimate.adjustedPublicLower (p:=p) paid
    · exact ⟨h.positive,h.logPos,h.deep,floor,(by nlinarith only [h.room,mul_le_mul_of_nonneg_right price h.logPos.le])⟩
    · exact (max_le_max (mul_le_mul_of_nonneg_left price (by norm_num)) le_rfl).trans (num ▸ size)

lemma sampleCost {k b δ:ℝ} (kp:0<k) (dn:0≤δ)
    (pricedMean:
      let M:=meanLog k b
      let q:=fun x=>log (log (M x))
      let J:=fun x=>q x+log (q x)+1
      ∀ᶠ x in atTop,1+log (1+M x/J x)-offset k b x≤δ) :
    ∀ᶠ x:ℝ in atTop,∀p:Params,0<p.ε→(p.n:ℝ)=samples x→
      log (2/p.ε)=accuracyLog k x→128≤(p.R/p.γ)^2→(p.R/p.γ)^2 ≤ inverseMargin k b x→
      let n:=(p.n:ℝ)
      let c:=(p.R/p.γ)^2
      (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^38*(1+n*c)*exp (δ*inverseMargin k b x) ∧
        n*c/2^143<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1 := by
  let M:=meanLog k b
  let q:=fun x=>log (log (M x))
  let J:=fun x=>q x+log (q x)+1
  let d:=offset k b
  obtain ⟨_,_,pos,prof⟩:=normalize kp b
  obtain ⟨wm,_,_⟩:=depth kp tendsto_id prof pos
  have high:=wm.eventually_ge_atTop 128
  have low:∀ᶠ x in atTop,1+log (1+M x/J x)-d x≤δ:=pricedMean
  obtain ⟨_,_,event⟩:=scaled kp b
  filter_upwards [event,low,high,pos] with x h lo hi mp p ep num accuracy floor price
  let n:=(p.n:ℝ)
  let c:=(p.R/p.γ)^2
  have cm:128≤c:=floor
  let C:=inverseMargin k b x
  have cap:0<C:=(show 0<c by linarith).trans_le price
  have cp:0<c:=by linarith
  have np:0<n:=by rw [show n=samples x from num];exact exp_pos _
  obtain ⟨_,mean,fits⟩:=physical ep num accuracy floor price h.1 h.2
  have q1:1≤q x:=by
    apply (le_log_iff_exp_le (show 0<log (M x) by linarith only [hi])).mpr
    linarith only [hi,exp_one_lt_d9]
  have jp:0<J x:=by dsimp only [J];linarith only [q1,log_nonneg q1]
  have base:0<1+M x/J x:=by positivity
  have dp:d x ≠ 0:=by
    intro bad
    have z:inverseMargin k b x=0:=by unfold inverseMargin;change exp x/d x=0;rw [bad,div_zero]
    linarith only [floor,price,z]
  have iden:C*d x=exp x:=div_mul_cancel₀ _ dp
  let F:=exp (δ*C)
  have fpos:0<F:=exp_pos _
  have f1:1≤F:=Real.one_le_exp (mul_nonneg dn cap.le)
  have root:(exp 1*(1+M x/J x))^C≤n*F:=by
    apply (log_le_log_iff (rpow_pos_of_pos (mul_pos (exp_pos _) base) _) (mul_pos np fpos)).mp
    rw [log_mul np.ne' fpos.ne',show log F=δ*C from log_exp _,log_rpow (mul_pos (exp_pos _) base),log_mul (exp_pos _).ne' base.ne',log_exp,show n=samples x from num,show log (samples x)=exp x from log_exp _]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos cap.le (sub_nonpos.mpr lo),iden]
  have ub:=pricedAt ep (show 1≤(p.R/p.γ)^2 by linarith only [cm]) price
  dsimp only at ub
  rw [←mean] at ub
  have up:=ub hi
  have cash:⌊n*c/2^143⌋₊≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=(le_max_left ..).trans fits
  refine ⟨?_,(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr cash) le_rfl)⟩
  change _≤2^35*(1+n*c+5*(exp 1*(1+M x/J x))^C)+1 at up
  change _ ≤2^38*(1+n*c)*F
  have nc:=mul_le_mul_of_nonneg_left cm np.le
  have nc1:0≤n*c:=mul_nonneg np.le cp.le
  nlinarith only [up,root,mul_le_mul_of_nonneg_right nc fpos.le,mul_le_mul_of_nonneg_left f1 nc1,nc1,np,f1]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate

lemma sampleIndex {P:ℝ→Params→Prop}
    (large:∀ᶠ x in atTop, ∀p:Params,(p.n:ℝ)=samples x→P x p) :
    ∃n₀:ℕ,∀p:Params,n₀≤(p.n:ℕ)→P (log (log (p.n:ℝ))) p := by
  have nT:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have xT:Tendsto (fun n:ℕ=>log (log (n:ℝ))) atTop atTop:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp nT)
  have hit:=xT.eventually large
  obtain ⟨n₀,after⟩:=eventually_atTop.1 (hit.and (nT.eventually_gt_atTop 1))
  refine ⟨n₀,fun p le=>?_⟩
  obtain ⟨use,n1⟩:=after (p.n:ℕ) le
  apply use p
  dsimp only [samples];rw [exp_log (log_pos n1),exp_log (zero_lt_one.trans n1)]

lemma sampleInterval {k:ℝ} (kp:0<k) :
    ∃n₀:ℕ,∀p:Params,n₀≤(p.n:ℕ)→0<p.ε→
    let n:=(p.n:ℝ)
    let x:=log (log n)
    let c:=(p.R/p.γ)^2
    log (2/p.ε)=accuracyLog k x → 128≤c → c ≤ inverseMargin k (1+log k) x →
      (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^38*(1+n*c) ∧
        n*c/2^143<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1 := by
  let b:=1+log k
  have eq:=equalBoundary kp
  have paid:=sampleCost (k:=k) (b:=b) (δ:=0) kp (by norm_num) (eq.mono fun _ h=>sub_nonpos.mpr h)
  let P:=fun (x:ℝ) (p:Params)=>0<p.ε→log (2/p.ε)=accuracyLog k x→128≤(p.R/p.γ)^2→(p.R/p.γ)^2 ≤ inverseMargin k b x→
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^38*(1+(p.n:ℝ)*(p.R/p.γ)^2) ∧
    (p.n:ℝ)*(p.R/p.γ)^2/2^143<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1
  apply sampleIndex (P:=P)
  filter_upwards [paid] with x h p num ep acc cm price
  simpa only [zero_mul,Real.exp_zero,mul_one] using h p ep num acc cm price

lemma aboveBoundary {k b δ η:ℝ} (kp:0<k) (dlt:δ<1+log k-b) (cap:1+log k-b<η) (pos:0≤η) :
    ∃n₀:ℕ,∀p:Params,n₀≤(p.n:ℕ)→0<p.ε→
    let n:=(p.n:ℝ)
    let x:=log (log n)
    let c:=(p.R/p.γ)^2
    log (2/p.ε)=accuracyLog k x → c=inverseMargin k b x →
      n*c*exp (δ*c)<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1 ∧
        (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^38*(1+n*c)*exp (η*c) := by
  have paid:=sampleCost (k:=k) (b:=b) (δ:=η) kp pos ((boundary kp b).eventually_le_const cap)
  obtain ⟨_,_,event⟩:=scaled kp b
  let P:=fun (x:ℝ) (p:Params)=>0<p.ε→log (2/p.ε)=accuracyLog k x→(p.R/p.γ)^2=inverseMargin k b x→
    (p.n:ℝ)*(p.R/p.γ)^2*exp (δ*(p.R/p.γ)^2)<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1 ∧
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^38*(1+(p.n:ℝ)*(p.R/p.γ)^2)*exp (η*(p.R/p.γ)^2)
  apply sampleIndex (P:=P)
  filter_upwards [paid,event,exponentialExcess kp b dlt] with x h gate low p num ep acc price
  have cm:128≤(p.R/p.γ)^2:=by rw [price];exact gate.1.margin
  have up:=(h p ep num acc cm price.le).1
  rw [←price] at up
  have fit:=(physical ep num acc cm price.le gate.1 gate.2).2.2
  have lb: TournamentEstimate.adjusted (lambda k x) ((p.R/p.γ)^2)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=(le_max_right ..).trans fit
  rw [←num,←price] at low
  exact ⟨low.trans_le (add_le_add (Nat.cast_le.mpr lb) le_rfl),up⟩

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate

lemma necessaryInterval {k b δ:ℝ} (kp:0<k) (gap:δ<1+log k-b) :
    ∃n₀:ℕ,∀p:Params,n₀≤(p.n:ℕ)→0<p.ε→
    let n:=(p.n:ℝ)
    let x:=log (log n)
    let c:=(p.R/p.γ)^2
    log (2/p.ε)=accuracyLog k x → inverseMargin k b x≤c → c≤ceilingPrice k x →
      n*c*exp (δ*c)<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1 := by
  let P:=fun (x:ℝ) (p:Params)=>0<p.ε→log (2/p.ε)=accuracyLog k x→ inverseMargin k b x≤(p.R/p.γ)^2→
    (p.R/p.γ)^2≤ceilingPrice k x→
    (p.n:ℝ)*(p.R/p.γ)^2*exp (δ*(p.R/p.γ)^2)<(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1
  apply sampleIndex (P:=P)
  filter_upwards [intervalExcess kp b gap] with x span p num ep acc low high
  let n:=(p.n:ℝ)
  let c:=(p.R/p.γ)^2
  obtain ⟨g,room,fail⟩:=span c low high
  have np:0<n:=by change 0<(p.n:ℝ);rw [num];exact exp_pos _
  have logn:log n=exp x:=by change log (p.n:ℝ)=_;rw [num];exact log_exp _
  have ell:lambda k x=log (1/(2*n*p.ε)):=by
    dsimp only [lambda];rw [←acc,log_div (by norm_num) ep.ne',one_div,log_inv,
      log_mul (by positivity) ep.ne',log_mul (by norm_num) np.ne',logn];ring
  rw [←num] at room fail
  have budget:=TournamentEstimate.adjustedPublicLower (p:=p) ell g room
  exact fail.trans_le (add_le_add (Nat.cast_le.mpr ((le_max_right ..).trans budget)) le_rfl)

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
