import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real
variable {ι:Type*} {l:Filter ι}

lemma positiveOfRatio {f g:ι→ℝ} {a:ℝ} (ap:0<a) (q:Tendsto (fun i=>f i/g i) l (𝓝 a))
    (hg:Tendsto g l atTop) : Tendsto f l atTop := by
  apply (Tendsto.pos_mul_atTop ap q hg).congr'
  filter_upwards [hg.eventually_gt_atTop 0] with i gi using div_mul_cancel₀ _ gi.ne'

lemma logRatio {f g:ι→ℝ} {a:ℝ} (ap:0<a) (q:Tendsto (fun i=>f i/g i) l (𝓝 a))
    (hg:Tendsto g l atTop) : Tendsto (fun i=>log (f i)-log (g i)) l (𝓝 (log a)) := by
  apply (q.log ap.ne').congr'
  filter_upwards [(positiveOfRatio ap q hg).eventually_gt_atTop 0,hg.eventually_gt_atTop 0] with i fi gi
  exact log_div fi.ne' gi.ne'

lemma ratioOfOffset {f g:ι→ℝ} {a:ℝ} (q:Tendsto (fun i=>f i-g i) l (𝓝 a))
    (hg:Tendsto g l atTop) : Tendsto (fun i=>f i/g i) l (𝓝 1) := by
  have u: Tendsto (fun i=>(f i-g i)/g i+1) l (𝓝 1):=by simpa using (q.div_atTop hg).add_const 1
  apply u.congr'
  filter_upwards [hg.eventually_gt_atTop 0] with i gi
  field_simp;ring

lemma logOver {f:ι→ℝ} (hf:Tendsto f l atTop) : Tendsto (fun i=>log (f i)/f i) l (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf

lemma depth {m x:ι→ℝ} {b:ℝ} (bp:0<b) (hx:Tendsto x l atTop)
    (profile:Tendsto (fun i=>log (m i)-b*x i-log (x i)) l (𝓝 (log b)))
    (mp:∀ᶠ i in l,0<m i) :
    let w:=fun i=>log (m i)
    let q:=fun i=>log (w i)
    let J:=fun i=>q i+log (q i)+1
    Tendsto w l atTop ∧ Tendsto (fun i=>log (J i)-log (log (x i))) l (𝓝 0) ∧
    Tendsto (fun i=>log (1+m i/J i)-b*x i-log (x i)+log (log (x i))) l (𝓝 (log b)) := by
  intro w q J
  have lx:Tendsto (fun i=>log (x i)) l atTop:=Real.tendsto_log_atTop.comp hx
  have rat:Tendsto (fun i=>w i/x i) l (𝓝 b):=by
    have a:Tendsto (fun i=>(log (m i)-b*x i-log (x i))/x i+log (x i)/x i+b) l (𝓝 b):=by
      simpa using ((profile.div_atTop hx).add (logOver hx)).add_const b
    apply a.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with i hi;dsimp only [w];field_simp;ring
  have hw:=positiveOfRatio bp rat hx
  have hq:Tendsto q l atTop:=Real.tendsto_log_atTop.comp hw
  have logdiff:=logRatio bp rat hx
  have qr:Tendsto (fun i=>q i/log (x i)) l (𝓝 1):=ratioOfOffset logdiff lx
  have one:Tendsto (fun _ : ι=> (1:ℝ)) l (𝓝 1):=tendsto_const_nhds
  have jq:Tendsto (fun i=>J i/q i) l (𝓝 1):=by
    have a:Tendsto (fun i=>1+log (q i)/q i+1/q i) l (𝓝 1):=by simpa using (one.add (logOver hq)).add (one.div_atTop hq)
    apply a.congr'
    filter_upwards [hq.eventually_gt_atTop 0] with i hi;dsimp only [J];field_simp [hi.ne']
  have jr:Tendsto (fun i=>J i/log (x i)) l (𝓝 1):=by
    apply (show Tendsto (fun i=>J i/q i*(q i/log (x i))) l (𝓝 1) by simpa using jq.mul qr).congr'
    filter_upwards [hq.eventually_gt_atTop 0,lx.eventually_gt_atTop 0] with i hi li;field_simp [hi.ne',li.ne']
  have jdiff:Tendsto (fun i=>log (J i)-log (log (x i))) l (𝓝 0):=by simpa using logRatio zero_lt_one jr lx
  have hm:Tendsto m l atTop:=by
    apply (Real.tendsto_exp_atTop.comp hw).congr'
    filter_upwards [mp] with i hi using Real.exp_log hi
  have qw:Tendsto (fun i=>q i/w i) l (𝓝 0):=logOver hw
  have wm:Tendsto (fun i=>w i/m i) l (𝓝 0):=logOver hm
  have jm:Tendsto (fun i=>J i/m i) l (𝓝 0):=by
    have z:Tendsto (fun i=>J i/q i*(q i/w i)*(w i/m i)) l (𝓝 0):=by simpa using (jq.mul qw).mul wm
    apply z.congr'
    filter_upwards [hq.eventually_gt_atTop 0,hw.eventually_gt_atTop 0,mp] with i qi wi mi;field_simp [qi.ne',wi.ne',mi.ne']
  have adv:Tendsto (fun i=>log (1+J i/m i)) l (𝓝 0):=by
    simpa using ((one.add jm).log (by norm_num: (1:ℝ)+0≠0))
  refine ⟨hw,jdiff,?_⟩
  apply (show Tendsto (fun i=>(log (m i)-b*x i-log (x i))-(log (J i)-log (log (x i)))+log (1+J i/m i)) l (𝓝 (log b)) by simpa using (profile.sub jdiff).add adv).congr'
  filter_upwards [mp,(positiveOfRatio zero_lt_one jr lx).eventually_gt_atTop 0] with i mi ji
  have eq:1+m i/J i=m i/J i*(1+J i/m i):=by field_simp;ring
  rw [eq,log_mul (div_pos mi ji).ne' (by positivity),log_div mi.ne' ji.ne']
  ring

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
