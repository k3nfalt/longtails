import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleScale

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real

lemma equalBoundary {k:ℝ} (kp:0<k) :
    let b:=1+log k
    let d:=offset k b
    let M:=meanLog k b
    let q:=fun x=>log (log (M x))
    let J:=fun x=>q x+log (q x)+1
    ∀ᶠ x in atTop, 1+log (1+M x/J x) ≤ d x := by
  intro b d M q J
  let c:=inverseMargin k b
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  have hy:=tendsto_log_atTop.comp hx
  obtain ⟨hc,_,pos,prof⟩:=normalize kp b
  have dr:=offsetRatio kp b
  have hd:=positiveOfRatio kp dr hx
  have y2:Tendsto (fun x:ℝ=>(log x)^2/x) atTop (𝓝 0):=by
    have h:Tendsto (fun x:ℝ=>x^2/exp x) atTop (𝓝 0):=by
      simpa only [rpow_two,one_mul,neg_mul,exp_neg,div_eq_mul_inv] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
    apply (h.comp hy).congr'
    filter_upwards [hx.eventually_gt_atTop 0] with x xp;dsimp;rw [exp_log xp]
  have rat:Tendsto (fun x:ℝ=>log (M x)/x) atTop (𝓝 k):=by
    apply (show Tendsto (fun x:ℝ=>(log (M x)-k*x-log x)/x+log x/x+k) atTop (𝓝 k) by simpa using ((prof.div_atTop hx).add (logOver hx)).add_const k).congr'
    filter_upwards [hx.eventually_gt_atTop 0] with x xp;field_simp;ring
  have hz:=positiveOfRatio kp rat hx
  have qq:Tendsto q atTop atTop:=tendsto_log_atTop.comp hz
  have diff:Tendsto (fun x=>q x-log x) atTop (𝓝 (log k)):=logRatio kp rat hx
  have qdiff:=diff.eventually_const_lt (show log k-1<log k by linarith)
  have ej:∀ᶠ x in atTop,log x+1≤J x:=by
    filter_upwards [qdiff,(tendsto_log_atTop.comp qq).eventually_gt_atTop (1-log k)] with x ql ql'
    change 1-log k<log (q x) at ql'
    dsimp only [J];linarith only [ql,ql']
  have err:∀ᶠ x in atTop,17*log 2+2*log (c x)≤exp (k*x):=by
    have xe:=xOverExp kp
    filter_upwards [hx.eventually_gt_atTop 20,hd.eventually_gt_atTop 1,
      xe.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with x xx dd ee
    have c0:0<c x:=by change 0<exp x/d x;exact div_pos (exp_pos _) (by linarith)
    have lc:log (c x)≤x:=by
      rw [show c x=exp x/d x from rfl,log_div (exp_pos _).ne' (show d x>0 by linarith).ne',log_exp]
      linarith only [log_nonneg dd.le]
    have expbound:4*x<exp (k*x):=by linarith only [(div_lt_iff₀ (exp_pos _)).mp ee]
    linarith only [expbound,lc,xx,log_two_lt_d9]
  filter_upwards [hy.eventually_gt_atTop (max b 1),hc.eventually_gt_atTop 1,
    hd.eventually_gt_atTop 1,hx.eventually_gt_atTop 1,ej,err,pos,
    y2.eventually_lt_const (show 0<k/5 by positivity)]
    with x yy c1 d1 xx ji small mp ys
  let y:=log x
  have y1:1≤y:=le_trans (le_max_right _ _) yy.le
  have yb:b≤y:=le_trans (le_max_left _ _) yy.le
  have lnyp:0≤log y:=log_nonneg y1
  have bound:d x≤k*x+2*y:=by dsimp only [d,offset];change k*x+y-log y+b≤_;linarith only [yb,lnyp]
  have room:5*y^2≤k*x:=by linarith only [(div_lt_iff₀ (show 0<x by linarith)).mp ys]
  have ex1:1≤exp (k*x):=one_le_exp (mul_nonneg kp.le (by linarith))
  have j0:0<J x:=by linarith only [ji,y1]
  have d0:0<d x:=by linarith only [d1]
  have c0:0<c x:=by linarith only [c1]
  have ex:(accuracyLog k x)/c x=exp (k*x)*d x:=by
    rw [show accuracyLog k x=exp x*exp (k*x) from by unfold accuracyLog;rw [←exp_add];congr 1;ring,
      show c x=exp x/d x from rfl];field_simp
  have ma:M x≤exp (k*x)*(k*x+3*y):=by
    have h: (17*log 2+2*log (c x))/c x≤exp (k*x):=by
      apply (div_le_iff₀ c0).mpr
      exact small.trans (le_mul_of_one_le_right (exp_pos _).le c1.le)
    change (accuracyLog k x+17*log 2+2*log (c x))/c x≤_
    rw [add_assoc,add_div,ex]
    nlinarith only [h,mul_le_mul_of_nonneg_left bound (exp_pos (k*x)).le,
      mul_le_mul_of_nonneg_left y1 (exp_pos (k*x)).le]
  have target:exp (d x-1)=exp (k*x)*(k*x/y):=by
    rw [show d x-1=k*x+log x-log y+log k by dsimp only [d,offset,b,y];ring,
      exp_add,exp_sub,exp_add,exp_log (show 0<x by linarith),exp_log (show 0<y by linarith),exp_log kp];ring
  have cash:exp (k*x)*(k*x+3*y)+(y+1)≤exp (d x-1)*(y+1):=by
    rw [target]
    have paid:3*y^2+(y^2+y)≤k*x:=by nlinarith only [room,mul_le_mul_of_nonneg_right y1 (show 0≤y by linarith)]
    have ey:y^2+y≤exp (k*x)*(y^2+y):= le_mul_of_one_le_left (by positivity) ex1
    apply (mul_le_mul_iff_left₀ (show 0<y by linarith)).mp
    field_simp
    nlinarith only [ey,mul_le_mul_of_nonneg_left paid (exp_pos (k*x)).le]
  have ef:1+M x/J x≤exp (d x-1):=by
    have pre:1+M x/(y+1)≤exp (d x-1):=by
      rw [←le_sub_iff_add_le',div_le_iff₀ (show 0<y+1 by linarith)]
      linarith only [ma,cash,show (exp (d x-1)-1)*(y+1)=exp (d x-1)*(y+1)-(y+1) by ring]
    exact (add_le_add_right (div_le_div_of_nonneg_left mp.le (show 0<y+1 by linarith) ji) 1).trans pre
  linarith only [(log_le_iff_le_exp (show 0<1+M x/J x by positivity)).mpr ef]
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
