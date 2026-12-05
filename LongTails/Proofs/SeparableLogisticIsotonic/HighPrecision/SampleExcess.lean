import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleScale
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFrontier

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real TournamentEstimate

lemma logDenominator {lambda : ℝ → ℝ} {g:ℝ} (gp:0<g)
    (zl : Tendsto (fun x=>log (lambda x)/x) atTop (𝓝 g)) :
    let z:=fun x=>log (lambda x)
    let q:=fun x=>log (z x)
    let J:=fun x=>q x+log (q x)+1
    Tendsto (fun x=>log (J x)-log (log x)) atTop (𝓝 0) := by
  intro z q J
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  have lx:=tendsto_log_atTop.comp hx
  have hz:=positiveOfRatio gp zl hx
  have hq:Tendsto q atTop atTop:=tendsto_log_atTop.comp hz
  have qx:Tendsto (fun x=>q x/log x) atTop (𝓝 1):=ratioOfOffset (logRatio gp zl hx) lx
  have one:Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  have jq:Tendsto (fun x=>J x/q x) atTop (𝓝 1):=by
    apply (show Tendsto (fun x:ℝ=>1+log (q x)/q x+1/q x) atTop (𝓝 1) by simpa using (one.add (logOver hq)).add (one.div_atTop hq)).congr'
    filter_upwards [hq.eventually_gt_atTop 0] with x q0;dsimp only [J];field_simp [q0.ne']
  have jx:Tendsto (fun x=>J x/log x) atTop (𝓝 1):=by
    apply (show Tendsto (fun x:ℝ=>J x/q x*(q x/log x)) atTop (𝓝 1) by simpa using jq.mul qx).congr'
    filter_upwards [hq.eventually_gt_atTop 0,lx.eventually_gt_atTop 0] with x q0 x0;field_simp [q0.ne',x0.ne']
  simpa using logRatio zero_lt_one jx lx

lemma lowerBoundary {k:ℝ} (kp:0<k) (b:ℝ) {lambda:ℝ→ℝ}
    (ll : Tendsto (fun x=>lambda x/accuracyLog k x) atTop (𝓝 1))
    (zl : Tendsto (fun x=>log (lambda x)/x) atTop (𝓝 (1+k)))
    (xc : Tendsto (fun x=>x/inverseMargin k b x) atTop (𝓝 0))
    (cz : Tendsto (fun x=>inverseMargin k b x*log (lambda x)/lambda x) atTop (𝓝 0))
    (room : ∀ᶠ x in atTop, ThermalInputs (lambda x) (inverseMargin k b x))
    {δ:ℝ} (dlt:δ<1+log k-b) :
    ∀ᶠ x in atTop, δ < log (((adjusted (lambda x) (inverseMargin k b x):ℕ):ℝ)+1)/inverseMargin k b x-offset k b x := by
  let c:=inverseMargin k b
  let d:=offset k b
  let z:=fun x=>log (lambda x)
  let q:=fun x=>log (z x)
  let J:=fun x=>q x+log (q x)+1
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  have pos:0<1+k:=by linarith
  have hL:Tendsto (accuracyLog k) atTop atTop:=tendsto_exp_atTop.comp (Tendsto.const_mul_atTop pos hx)
  have hl:Tendsto (fun x=>z x-(1+k)*x) atTop (𝓝 0):=by simpa only [accuracyLog,log_exp,log_one] using logRatio zero_lt_one ll hL
  have dx:=offsetRatio kp b
  have hd:=positiveOfRatio kp dx hx
  have ld:=logRatio kp dx hx
  have hq:Tendsto q atTop atTop:=tendsto_log_atTop.comp (positiveOfRatio pos zl hx)
  have jx:=logDenominator pos zl
  have zc:Tendsto (fun x=>z x/c x) atTop (𝓝 0):=by
    apply (show Tendsto (fun x:ℝ=>(z x/x)*(x/c x)) atTop (𝓝 0) by simpa using zl.mul xc).congr'
    filter_upwards [hx.eventually_gt_atTop 0] with x x0;field_simp [x0.ne']
  have invq:Tendsto (fun x=>20/q x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hq
  have center:Tendsto (fun x:ℝ=>1+log (lambda x/(c x*J x))-d x) atTop (𝓝 (1+log k-b)):=by
    have cc:Tendsto (fun _:ℝ=>1-b) atTop (𝓝 (1-b)):=tendsto_const_nhds
    have f:Tendsto (fun x:ℝ=>(1-b)+(z x-(1+k)*x)+(log (d x)-log x)-(log (J x)-log (log x))) atTop (𝓝 (1+log k-b)):=by
      convert ((cc.add hl).add ld).sub jx using 1; ring_nf
    apply f.congr'
    filter_upwards [hd.eventually_gt_atTop 0,room,hq.eventually_gt_atTop 1] with x d0 r q1
    have c0:0<c x:=by linarith only [r.margin]
    have j0:0<J x:=by dsimp only [J];linarith only [q1,log_nonneg q1.le]
    rw [log_div r.positive.ne' (mul_pos c0 j0).ne',log_mul c0.ne' j0.ne',
      show c x=exp x/d x from rfl,log_div (exp_pos _).ne' d0.ne',log_exp]
    dsimp only [z,d,offset];ring
  have fin:Tendsto (fun x:ℝ=>1+log (lambda x/(c x*J x))-d x-9*(z x/c x)-20/q x-128*(c x*z x/lambda x)) atTop (𝓝 (1+log k-b)):=by
    simpa only [mul_zero,sub_zero] using ((center.sub (zc.const_mul 9)).sub invq).sub (cz.const_mul 128)
  filter_upwards [fin.eventually_const_lt dlt,room] with x small r
  have c0:0<c x:=by linarith only [r.margin]
  have base:=priceFloor r
  change c x*(log (lambda x/(c x*J x))+1)-9*z x-20*c x/q x-128*c x^2*z x/lambda x≤_ at base
  have eq:c x*((1+log (lambda x/(c x*J x)))-9*(z x/c x)-20/q x-128*(c x*z x/lambda x))=
      c x*(log (lambda x/(c x*J x))+1)-9*z x-20*c x/q x-128*c x^2*z x/lambda x:=by field_simp;ring
  change δ < _/c x-d x
  apply lt_of_lt_of_le small
  have covered : (1+log (lambda x/(c x*J x)))-9*(z x/c x)-20/q x-128*(c x*z x/lambda x) ≤
      log (((adjusted (lambda x) (c x):ℕ):ℝ)+1)/c x := by
    apply (le_div_iff₀ c0).mpr
    rw [mul_comm,eq]
    exact base
  change _ ≤ log (((adjusted (lambda x) (c x):ℕ):ℝ)+1)/c x-d x
  linarith only [covered]
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real TournamentEstimate

lemma adjustedBoundary {k:ℝ} (kp:0<k) (b:ℝ) {δ:ℝ} (dlt:δ<1+log k-b) :
    let c:=inverseMargin k b
    let Λ:=lambda k
    ∀ᶠ x in atTop, δ < log (((adjusted (Λ x) (c x):ℕ):ℝ)+1)/c x-offset k b x := by
  intro c Λ
  obtain ⟨ll,ht,zl⟩:=lambdaScale kp
  obtain ⟨xc,cz2,gate⟩:=scaled kp b
  have hz:=tendsto_log_atTop.comp ht
  have cz:Tendsto (fun x:ℝ=>c x*log (Λ x)/Λ x) atTop (𝓝 0):=by
    apply (cz2.div_atTop hz).congr'
    filter_upwards [hz.eventually_gt_atTop 0] with x z0; dsimp only [Function.comp_apply, c, Λ]; ring_nf; field_simp [show log (lambda k x)≠0 from z0.ne']
  exact lowerBoundary kp b ll zl xc cz (gate.mono fun _ g=>g.1) dlt

lemma exponentialExcess {k:ℝ} (kp:0<k) (b:ℝ) {δ:ℝ} (dlt:δ<1+log k-b) :
    let c:=inverseMargin k b
    let Λ:=lambda k
    ∀ᶠ x in atTop, samples x*c x*exp (δ*c x) < ((adjusted (Λ x) (c x):ℕ):ℝ)+1 := by
  intro c Λ
  have ξ:δ<(δ+(1+log k-b))/2:=by linarith
  have η:(δ+(1+log k-b))/2<1+log k-b:=by linarith
  obtain ⟨hc,_,_,_⟩:=normalize kp b
  have logc:=logOver hc
  filter_upwards [adjustedBoundary kp b η,hc.eventually_gt_atTop 0,
    logc.eventually_lt_const (show (0:ℝ)<(δ+(1+log k-b))/2-δ by linarith),
    (positiveOfRatio kp (offsetRatio kp b) tendsto_id).eventually_gt_atTop 0] with x low cx lc dp
  have dprod:c x*offset k b x=exp x:=div_mul_cancel₀ _ dp.ne'
  apply (log_lt_log_iff (mul_pos (mul_pos (exp_pos _) cx) (exp_pos _)) (by positivity)).mp
  rw [log_mul (mul_pos (exp_pos _) cx).ne' (exp_pos _).ne',log_mul (exp_pos _).ne' cx.ne',log_exp]
  rw [log_exp]
  have low' := (lt_div_iff₀ cx).mp (lt_sub_iff_add_lt.mp low)
  have lc':=(div_lt_iff₀ cx).mp lc
  linarith only [low',lc',dprod,show offset k b x*c x=c x*offset k b x by ring]
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
