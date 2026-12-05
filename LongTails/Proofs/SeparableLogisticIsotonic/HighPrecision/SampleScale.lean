import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.LogarithmicLimits
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.AdaptivePrice
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.UniformComparison

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real

noncomputable def offset (k b x:ℝ):ℝ:=k*x+log x-log (log x)+b
noncomputable def inverseMargin (k b x:ℝ):ℝ:=exp x/offset k b x
noncomputable def accuracyLog (k x:ℝ):ℝ:=exp ((1+k)*x)
noncomputable def meanLog (k b x:ℝ):ℝ:=(accuracyLog k x+17*log 2+2*log (inverseMargin k b x))/inverseMargin k b x

lemma xOverExp {k:ℝ} (kp:0<k) : Tendsto (fun x:ℝ=>x/exp (k*x)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one,neg_mul,Real.exp_neg,div_eq_mul_inv] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k kp

lemma offsetRatio {k:ℝ} (_kp:0<k) (b:ℝ) : Tendsto (fun x=>offset k b x/x) atTop (𝓝 k) := by
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  have l1:Tendsto (fun x:ℝ=>log x/x) atTop (𝓝 0):=logOver hx
  have l2:Tendsto (fun x:ℝ=>log (log x)/x) atTop (𝓝 0):=by
    have t:Tendsto (fun x:ℝ=>log (log x)/log x*(log x/x)) atTop (𝓝 0):=by simpa using (logOver Real.tendsto_log_atTop).mul l1
    apply t.congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x lx xp
    field_simp [lx.ne',xp.ne']
  have h0:Tendsto (fun _ :ℝ=>k) atTop (𝓝 k):=tendsto_const_nhds
  have bo:Tendsto (fun x:ℝ=>b/x) atTop (𝓝 0):=(tendsto_const_nhds (x:=b)).div_atTop hx
  apply (show Tendsto (fun x:ℝ=>k+log x/x-log (log x)/x+b/x) atTop (𝓝 k) by simpa using ((h0.add l1).sub l2).add bo).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp;dsimp only [offset];field_simp [xp.ne']

lemma normalize {k:ℝ} (kp:0<k) (b:ℝ) :
    let c:=inverseMargin k b
    let M:=meanLog k b
    Tendsto c atTop atTop ∧ Tendsto (fun x=>log (c x)/x) atTop (𝓝 1) ∧
      (∀ᶠ x in atTop,0<M x) ∧
      Tendsto (fun x=>log (M x)-k*x-log x) atTop (𝓝 (log k)) := by
  intro c M
  let d:=offset k b
  let L:=accuracyLog k
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  have dr:Tendsto (fun x=>d x/x) atTop (𝓝 k):=offsetRatio kp b
  have hd:Tendsto d atTop atTop:=positiveOfRatio kp dr hx
  have xd:=logRatio kp dr hx
  have ld:Tendsto (fun x=>log (d x)/x) atTop (𝓝 0):=by
    have h:Tendsto (fun x:ℝ=>(log (d x)-log x)/x+log x/x) atTop (𝓝 0):=by simpa using (xd.div_atTop hx).add (logOver hx)
    apply h.congr';filter_upwards with x;ring
  have lc:Tendsto (fun x=>log (c x)/x) atTop (𝓝 1):=by
    have h:Tendsto (fun x:ℝ=>1-log (d x)/x) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ld
    apply h.congr'
    filter_upwards [hd.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x dx xp
    rw [show c x=exp x/d x from rfl,log_div (exp_pos _).ne' dx.ne',log_exp];field_simp
  have cl:Tendsto (fun x=>log (c x)) atTop atTop:=positiveOfRatio zero_lt_one lc hx
  have hc:Tendsto c atTop atTop:=by
    apply (Real.tendsto_exp_atTop.comp cl).congr'
    filter_upwards [hd.eventually_gt_atTop 0] with x dx using exp_log (div_pos (exp_pos _) dx)
  have a:0<1+k:=by linarith
  have hL:Tendsto L atTop atTop:=Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop a hx)
  have logs:Tendsto (fun x=>log (c x)/L x) atTop (𝓝 0):=by
    apply (show Tendsto (fun x=>log (c x)/x*(x/L x)) atTop (𝓝 0) by simpa only [mul_zero, L, accuracyLog] using lc.mul (xOverExp a)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp;field_simp [xp.ne']
  let A:=fun x=>L x+17*log 2+2*log (c x)
  have ar:Tendsto (fun x=>A x/L x) atTop (𝓝 1):=by
    have con:Tendsto (fun x=>17*log 2/L x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hL
    have h:Tendsto (fun x:ℝ=>1+17*log 2/L x+2*(log (c x)/L x)) atTop (𝓝 1):=by
      simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add con).add (logs.const_mul 2)
    apply h.congr';filter_upwards [hL.eventually_gt_atTop 0] with x pos;dsimp only [A];field_simp [pos.ne']
  have ma:∀ᶠ x in atTop,0<M x:=by
    filter_upwards [(positiveOfRatio zero_lt_one ar hL).eventually_gt_atTop 0,hc.eventually_gt_atTop 0] with x ax cx using div_pos ax cx
  have ex:Tendsto (fun x=>log (A x)-log (L x)) atTop (𝓝 0):=by simpa using logRatio zero_lt_one ar hL
  refine ⟨hc,lc,ma,?_⟩
  apply (show Tendsto (fun x=>(log (A x)-log (L x))+(log (d x)-log x)) atTop (𝓝 (log k)) by simpa using ex.add xd).congr'
  filter_upwards [(positiveOfRatio zero_lt_one ar hL).eventually_gt_atTop 0,hc.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with x ax cx dx
  rw [show M x=A x/c x from rfl,log_div ax.ne' cx.ne',show c x=exp x/d x from rfl,log_div (exp_pos _).ne' dx.ne',
      show L x=exp ((1+k)*x) from rfl,log_exp,log_exp]
  ring

lemma boundary {k:ℝ} (kp:0<k) (b:ℝ) :
    let d:=offset k b
    let M:=meanLog k b
    let q:=fun x=>log (log (M x))
    let J:=fun x=>q x+log (q x)+1
    Tendsto (fun x=>1+log (1+M x/J x)-d x) atTop (𝓝 (1+log k-b)) := by
  intro d M q J
  obtain ⟨_,_,pos,profile⟩:=normalize kp b
  obtain ⟨_,_,w⟩:=depth kp tendsto_id profile pos
  have cc:Tendsto (fun _:ℝ=>1-b) atTop (𝓝 (1-b)):=tendsto_const_nhds
  convert (cc.add w).congr' (show (fun x:ℝ=>1-b+(log (1+M x/J x)-k*x-log x+log (log x))) =ᶠ[atTop] (fun x=>1+log (1+M x/J x)-d x) from by filter_upwards with x;dsimp only [d,offset];ring) using 1
  ring_nf

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real

noncomputable def lambda (k x:ℝ):ℝ:=accuracyLog k x-exp x-2*log 2
noncomputable def samples (x:ℝ):ℝ:=exp (exp x)

lemma lambdaScale {k:ℝ} (kp:0<k) :
    let L:=accuracyLog k
    let Λ:=lambda k
    Tendsto (fun x=>Λ x/L x) atTop (𝓝 1) ∧ Tendsto Λ atTop atTop ∧
      Tendsto (fun x=>log (Λ x)/x) atTop (𝓝 (1+k)) := by
  intro L Λ
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  have k1:0<1+k:=by linarith
  have hl:Tendsto L atTop atTop:=Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop k1 hx)
  have r:Tendsto (fun x=>exp x/L x) atTop (𝓝 0):=by
    have z:=((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop kp hx)))
    apply z.congr'
    filter_upwards with x
    rw [show L x=exp x*exp (k*x) from by dsimp only [L,accuracyLog];rw [←exp_add];congr 1;ring]
    field_simp; rfl
  have rat:Tendsto (fun x=>Λ x/L x) atTop (𝓝 1):=by
    have con:Tendsto (fun x=>2*log 2/L x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hl
    apply (show Tendsto (fun x=>1-exp x/L x-2*log 2/L x) atTop (𝓝 1) by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub r).sub con).congr'
    filter_upwards [hl.eventually_gt_atTop 0] with x pos;dsimp only [Λ,lambda];change _= (L x-exp x-2*log 2)/L x;field_simp
  have top:=positiveOfRatio zero_lt_one rat hl
  have diff:Tendsto (fun x=>log (Λ x)-log (L x)) atTop (𝓝 0):=by simpa using logRatio zero_lt_one rat hl
  refine ⟨rat,top,?_⟩
  apply (show Tendsto (fun x=>(log (Λ x)-log (L x))/x+(1+k)) atTop (𝓝 (1+k)) by simpa using (diff.div_atTop hx).add_const (1+k)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  rw [show L x=exp ((1+k)*x) from rfl,log_exp];field_simp;ring

lemma scaled {k:ℝ} (kp:0<k) (b:ℝ) :
    let c:=inverseMargin k b
    let Λ:=lambda k
    let z:=fun x=>log (Λ x)
    Tendsto (fun x=>x/c x) atTop (𝓝 0) ∧ Tendsto (fun x=>c x*z x^2/Λ x) atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, TournamentEstimate.ThermalInputs (Λ x) (c x) ∧
        max (10*c x) (20*z x)≤samples x := by
  intro c Λ z
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  let d:=offset k b
  let L:=accuracyLog k
  have dr:Tendsto (fun x=>d x/x) atTop (𝓝 k):=offsetRatio kp b
  have hd:=positiveOfRatio kp dr hx
  obtain ⟨hc,_,_,_⟩:=normalize kp b
  obtain ⟨rl,hl,rz⟩:=lambdaScale kp
  have hz:Tendsto z atTop atTop:=Real.tendsto_log_atTop.comp hl
  have xd:Tendsto (fun x=>x^2/exp x) atTop (𝓝 0):=by
    simpa only [Real.rpow_two,one_mul,neg_mul,exp_neg,div_eq_mul_inv] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
  have xd':Tendsto (fun x=>x/c x) atTop (𝓝 0):=by
    apply (show Tendsto (fun x=>d x/x*(x^2/exp x)) atTop (𝓝 0) by simpa using dr.mul xd).congr'
    filter_upwards [hx.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with x xp dp
    rw [show c x=exp x/d x from rfl];field_simp
  have xk:Tendsto (fun x=>x^2/exp (k*x)) atTop (𝓝 0):=by
    simpa only [Real.rpow_two,neg_mul,exp_neg,div_eq_mul_inv] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 k kp
  have d0:Tendsto (fun x=>1/d x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hd
  have corr:Tendsto (fun x=>c x*z x^2/Λ x) atTop (𝓝 0):=by
    have temp:Tendsto (fun x=>1/d x*(z x/x)^2*(x^2/exp (k*x))/(Λ x/L x)) atTop (𝓝 0):=by
      simpa only [Pi.div_def,Pi.div_apply,zero_mul,zero_div,z,Λ,L] using ((d0.mul (rz.pow 2)).mul xk).div rl one_ne_zero
    apply temp.congr'
    filter_upwards [hx.eventually_gt_atTop 0,hd.eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with x xp dp lp
    rw [show c x=exp x/d x from rfl,show L x=exp x*exp (k*x) from by dsimp only [L,accuracyLog];rw [←exp_add];congr 1;ring]
    field_simp
  have cost:=corr.eventually_lt_const (by norm_num: (0:ℝ)<1/(2^16))
  have ce:Tendsto (fun x=>c x/exp x) atTop (𝓝 0):=by
    apply d0.congr';filter_upwards with x;dsimp only [c,inverseMargin,d];field_simp
  have ns:Tendsto (fun x=>exp x/samples x) atTop (𝓝 0):=by
    simpa only [one_mul,samples,Function.comp_def] using (xOverExp (k:=1) zero_lt_one).comp Real.tendsto_exp_atTop
  have cn:Tendsto (fun x=>c x/samples x) atTop (𝓝 0):=by
    apply (show Tendsto (fun x=>c x/exp x*(exp x/samples x)) atTop (𝓝 0) by simpa using ce.mul ns).congr'
    filter_upwards with x;field_simp
  have zn:Tendsto (fun x=>z x/samples x) atTop (𝓝 0):=by
    have temp:Tendsto (fun x=>z x/x*(x/exp x)*(exp x/samples x)) atTop (𝓝 0):=by
      simpa only [one_mul,mul_zero] using (rz.mul (xOverExp (k:=1) zero_lt_one)).mul ns
    apply temp.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with x xp;field_simp
  refine ⟨xd',corr,?_⟩
  filter_upwards [hl.eventually_gt_atTop 0,hz.eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp hz).eventually_ge_atTop 64,
    hc.eventually_ge_atTop 128,cost,cn.eventually_lt_const (by norm_num:(0:ℝ)<1/10),zn.eventually_lt_const (by norm_num:(0:ℝ)<1/20)] with x lp zp deep cm cc cv zv
  have npos:0<samples x:=exp_pos _
  rw [div_lt_iff₀ lp] at cc
  rw [div_lt_iff₀ npos] at cv zv
  exact ⟨⟨lp,by linarith,deep,cm,by nlinarith only [cc,mul_nonneg (show 0≤c x by linarith only [cm]) (show 0≤(z x)^2-z x by nlinarith only [zp,sq_nonneg (z x-1)])]⟩,
    max_le (by linarith) (by linarith)⟩

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
