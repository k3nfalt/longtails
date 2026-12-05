import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleExcess
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real TournamentEstimate

lemma interpolated {lo y hi a b h s:ℝ} (ha:0≤a) (hb:0≤b) (l:lo≤y) (r:y≤hi)
    (L:s≤h-lo-a*exp (-lo)-b*exp lo) (H:s≤h-hi-a*exp (-hi)-b*exp hi) :
    s≤h-y-a*exp (-y)-b*exp y:=by
  rcases eq_or_lt_of_le (l.trans r) with eq|lt
  · have :=le_antisymm l (r.trans eq.ge);simpa only [←this] using L
  let u:=(hi-y)/(hi-lo)
  let v:=(y-lo)/(hi-lo)
  have p:0≤u:=div_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr lt.le)
  have q:0≤v:=div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr lt.le)
  have sum:u+v=1:=by dsimp only [u,v];field_simp;ring
  have org:u*lo+v*hi=y:=by dsimp only [u,v];field_simp;ring
  have rev:u*(-lo)+v*(-hi) = -y:=by linarith only [org]
  have le1:=convexOn_exp.2 (Set.mem_univ lo) (Set.mem_univ hi) p q sum
  have le2:=convexOn_exp.2 (Set.mem_univ (-lo)) (Set.mem_univ (-hi)) p q sum
  simp only [smul_eq_mul,org,rev] at le1 le2
  have a1:=mul_le_mul_of_nonneg_left le1 hb
  have a2:=mul_le_mul_of_nonneg_left le2 ha
  nlinarith only [a1,a2,mul_le_mul_of_nonneg_left L p,mul_le_mul_of_nonneg_left H q,
    congrArg (fun x=>h*x) sum,congrArg (fun x=>s*x) sum,org]

noncomputable def ceilingPrice (k x:ℝ):ℝ:=lambda k x/(2^16*log (lambda k x))
noncomputable def logBill (k x c:ℝ):ℝ:=
  let Λ:=lambda k x
  let z:=log Λ
  let q:=log z
  let J:=q+log q+1
  1+log (Λ/J)-log c-(exp x+10*z)/c-128*c*z/Λ-20/q

lemma billBetween {k x l c h s:ℝ} (g:ThermalInputs (lambda k x) l) (low:l≤c) (high:c≤h)
    (L:s≤logBill k x l) (H:s≤logBill k x h) : s≤logBill k x c := by
  let Λ:=lambda k x
  let z:=log Λ
  let q:=log z
  let J:=q+log q+1
  have lp:0<l:=by linarith only [g.margin]
  have cp:=lp.trans_le low
  have hp:=cp.trans_le high
  let a:=exp x+10*z
  let b:=128*z/Λ
  let head:=1+log (Λ/J)-20/q
  have key (v:ℝ) (vp:0<v):logBill k x v=head-log v-a*exp (-log v)-b*exp (log v):=by
    dsimp only [logBill,head,b,a,Λ,z,q,J]
    rw [exp_neg,exp_log vp];ring
  rw [key _ lp] at L
  rw [key _ hp] at H
  rw [key _ cp]
  have zp:0<z:=g.logPos
  have ap:0≤a:=by dsimp only [a];positivity
  have vpos:0<Λ:=g.positive
  exact interpolated ap (show 0≤b by dsimp only [b];positivity) (log_le_log lp low) (log_le_log cp high) L H

lemma upperCap {k:ℝ} (kp:0<k) :
    Tendsto (fun x:ℝ=>logBill k x (ceilingPrice k x)) atTop atTop ∧
      ∀ᶠ x in atTop,10*ceilingPrice k x≤samples x := by
  let Λ:=lambda k
  let z:=fun x=>log (Λ x)
  let q:=fun x=>log (z x)
  let J:=fun x=>q x+log (q x)+1
  let C:=ceilingPrice k
  have hx:Tendsto (fun x:ℝ=>x) atTop atTop:=tendsto_id
  obtain ⟨rL,hl,rz⟩:=lambdaScale kp
  obtain ⟨hc,_,_,_⟩:=normalize kp 0
  obtain ⟨_,cz2,_⟩:=scaled kp 0
  have hz:Tendsto z atTop atTop:=tendsto_log_atTop.comp hl
  have hq:Tendsto q atTop atTop:=tendsto_log_atTop.comp hz
  have jq:Tendsto (fun x=>J x/q x) atTop (𝓝 1):=by
    have one:Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
    apply (show Tendsto (fun x:ℝ=>1+log (q x)/q x+1/q x) atTop (𝓝 1) by simpa using (one.add (logOver hq)).add (one.div_atTop hq)).congr'
    filter_upwards [hq.eventually_gt_atTop 0] with x qp;dsimp only [J];field_simp [qp.ne']
  have jz:Tendsto (fun x=>J x/z x) atTop (𝓝 0):=by
    apply (show Tendsto (fun x:ℝ=>J x/q x*(q x/z x)) atTop (𝓝 0) by simpa using jq.mul (logOver hz)).congr'
    filter_upwards [hq.eventually_gt_atTop 0] with x qp;field_simp [qp.ne']
  have zJ:Tendsto (fun x=>z x/J x) atTop atTop:=by
    apply tendsto_atTop_mono' _ (show ∀ᶠ x in atTop, (J x/z x)⁻¹≤z x/J x from by filter_upwards with x;simp)
    apply tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨jz,?_⟩)
    filter_upwards [hq.eventually_gt_atTop 1,hz.eventually_gt_atTop 0] with x qp zp
    exact div_pos (by dsimp only [J];linarith only [qp,log_nonneg qp.le]) zp
  have sh:Tendsto (fun x:ℝ=>z x*exp x/Λ x) atTop (𝓝 0):=by
    have t:=((rz.mul (xOverExp kp)).div rL one_ne_zero)
    simp only [mul_zero,zero_div] at t
    apply t.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with x xp
    change z x/x*(x/exp (k*x))/(Λ x/accuracyLog k x)=_
    rw [show accuracyLog k x=exp x*exp (k*x) from by unfold accuracyLog;rw [←exp_add];congr 1;ring]
    field_simp [xp.ne']
  have zterm:Tendsto (fun x:ℝ=>z x^2/Λ x) atTop (𝓝 0):=by
    apply (cz2.div_atTop hc).congr'
    filter_upwards [hc.eventually_gt_atTop 0] with x cp;field_simp [cp.ne'];rfl
  have const0:Tendsto (fun x:ℝ=>20/q x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hq
  have main:=tendsto_log_atTop.comp (Tendsto.const_mul_atTop (show 0<(2:ℝ)^16 by positivity) zJ)
  have mt:Tendsto (fun x:ℝ=>1+log (2^16*(z x/J x))-2^16*(z x*exp x/Λ x)-10*2^16*(z x^2/Λ x)-128/2^16-20/q x) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro v
    filter_upwards [main.eventually_gt_atTop (v+20*2^16),sh.eventually_lt_const zero_lt_one,
      zterm.eventually_lt_const zero_lt_one,const0.eventually_lt_const zero_lt_one] with x a b d e
    change v+20*2^16<log (2^16*(z x/J x)) at a
    linarith only [a,b,d,e]
  constructor
  · apply mt.congr'
    filter_upwards [hl.eventually_gt_atTop 0,hz.eventually_gt_atTop 0,hq.eventually_gt_atTop 1] with x lp zp qp
    have jp:0<J x:=by dsimp only [J];linarith only [qp,log_nonneg qp.le]
    have cap:0<C x:=div_pos lp (mul_pos (by positivity) zp)
    change _=1+log (Λ x/J x)-log (C x)-(exp x+10*z x)/C x-128*C x*z x/Λ x-20/q x
    have eq:(Λ x/J x)/C x=2^16*(z x/J x):=by change (Λ x/J x)/(Λ x/(2^16*z x))=_;field_simp [show Λ x≠0 from lp.ne']
    have logs:log (Λ x/J x)-log (C x)=log (2^16*(z x/J x)):=by rw [←log_div (div_pos lp jp).ne' cap.ne',eq]
    rw [add_sub_assoc (1:ℝ) (log (Λ x/J x)) (log (C x)),logs]
    change _=1+log (2^16*(z x/J x))-(exp x+10*z x)/(Λ x/(2^16*z x))-128*(Λ x/(2^16*z x))*z x/Λ x-20/q x
    field_simp [show Λ x≠0 from lp.ne',show z x≠0 from zp.ne'];ring
  · have ee:=xOverExp zero_lt_one
    filter_upwards [ee.eventually_lt_const (show 0<(1:ℝ)/(2*(1+k)) by positivity),hx.eventually_gt_atTop 10,hz.eventually_gt_atTop 1,hl.eventually_gt_atTop 0] with x er xp zp lp
    have yy:Λ x≤exp ((1+k)*x):=by dsimp only [Λ,lambda,accuracyLog];linarith only [exp_pos x,log_pos one_lt_two]
    have cw:C x≤Λ x:=div_le_self lp.le (show 1≤2^16*z x by linarith only [zp])
    have ex:2*((1+k)*x)<exp x:=by
      have m:=(div_lt_div_iff₀ (exp_pos (1*x)) (by positivity:0<2*(1+k))).mp er
      rw [one_mul,one_mul] at m
      linarith only [m]
    have eleft:10*exp ((1+k)*x)≤exp (exp x):=by
      apply (log_le_log_iff (by positivity) (exp_pos _)).mp
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
      have l10:=log_le_sub_one_of_pos (by norm_num:0<(10:ℝ))
      nlinarith only [ex,l10,xp,kp,mul_nonneg kp.le (show 0≤x by linarith)]
    exact (mul_le_mul_of_nonneg_left (cw.trans yy) (by norm_num:0≤(10:ℝ))).trans eleft
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open Filter Topology Real TournamentEstimate

lemma leftBill {k:ℝ} (kp:0<k) (b:ℝ) :
    Tendsto (fun x:ℝ=>logBill k x (inverseMargin k b x)) atTop (𝓝 (1+log k-b)) := by
  let c:=inverseMargin k b
  let d:=offset k b
  let Λ:=lambda k
  obtain ⟨ll,_,zl⟩:=lambdaScale kp
  obtain ⟨xc,cz2,g⟩:=scaled kp b
  have room:=g.mono fun _ r=>r.1
  let z:=fun x=>log (Λ x)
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
  have center:Tendsto (fun x:ℝ=>1+log (Λ x/(c x*J x))-d x) atTop (𝓝 (1+log k-b)):=by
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
  have hz:=positiveOfRatio pos zl hx
  have cz:Tendsto (fun x:ℝ=>c x*z x/Λ x) atTop (𝓝 0):=by
    apply (cz2.div_atTop hz).congr'
    filter_upwards [hz.eventually_gt_atTop 0] with x z0
    change c x*z x^2/Λ x/z x=c x*z x/Λ x
    field_simp [show z x≠0 from z0.ne']
  have fin:Tendsto (fun x:ℝ=>1+log (Λ x/(c x*J x))-d x-10*(z x/c x)-20/q x-128*(c x*z x/Λ x)) atTop (𝓝 (1+log k-b)):=by
    simpa only [mul_zero,sub_zero] using ((center.sub (zc.const_mul 10)).sub invq).sub (cz.const_mul 128)
  apply fin.congr'
  filter_upwards [g,hd.eventually_gt_atTop 0,hq.eventually_gt_atTop 1] with x gx dx qp
  have cp:0<c x:=by linarith only [gx.1.margin]
  have jp:0<J x:=by dsimp only [J];linarith only [qp,log_nonneg qp.le]
  change _=1+log (Λ x/J x)-log (c x)-(exp x+10*z x)/c x-128*c x*z x/Λ x-20/q x
  rw [log_div gx.1.positive.ne' (mul_pos cp jp).ne',log_mul cp.ne' jp.ne',log_div gx.1.positive.ne' jp.ne']
  have cost: exp x=c x*d x:=(div_mul_cancel₀ _ dx.ne').symm
  rw [cost]
  field_simp [cp.ne'];ring

lemma billPaid {k x c:ℝ} (h:ThermalInputs (lambda k x) c) :
    logBill k x c ≤ (log (((adjusted (lambda k x) c:ℕ):ℝ)+1)-log (samples x*c))/c := by
  let Λ:=lambda k x
  let z:=log Λ
  let q:=log z
  let J:=q+log q+1
  have cp:0<c:=by linarith only [h.margin]
  have zp:0<z:=h.logPos
  have qp:64≤q:=h.deep
  have jp:0<J:=by dsimp only [J];linarith only [qp,log_nonneg (show 1≤q by linarith)]
  have b:=priceFloor h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,lc⟩:=thermalGeometry h
  change c*(log (Λ/(c*J))+1)-9*z-20*c/q-128*c^2*z/Λ≤_ at b
  change log c≤z at lc
  rw [log_div h.positive.ne' (mul_pos cp jp).ne',log_mul cp.ne' jp.ne'] at b
  apply (le_div_iff₀ cp).mpr
  rw [log_mul (show samples x≠0 from (exp_pos _).ne') cp.ne',show log (samples x)=exp x by exact log_exp _]
  change (1+log (Λ/J)-log c-(exp x+10*z)/c-128*c*z/Λ-20/q)*c≤_
  rw [log_div h.positive.ne' jp.ne']
  have eqn: (1+(log Λ-log J)-log c-(exp x+10*z)/c-128*c*z/Λ-20/q)*c=
      c*(log Λ-(log c+log J)+1)-9*z-20*c/q-128*c^2*z/Λ-exp x-z:=by field_simp [cp.ne'];ring
  rw [eqn]
  linarith only [b,lc]

lemma intervalExcess {k:ℝ} (kp:0<k) (b:ℝ) {δ:ℝ} (gap:δ<1+log k-b) :
    ∀ᶠ x in atTop, ∀ c:ℝ, inverseMargin k b x≤c → c≤ceilingPrice k x →
      ThermalInputs (lambda k x) c ∧ max (10*c) (20*log (lambda k x))≤samples x ∧
      samples x*c*exp (δ*c)<((adjusted (lambda k x) c:ℕ):ℝ)+1 := by
  let ξ:=(δ+(1+log k-b))/2
  have ξlo:δ<ξ:=by dsimp only [ξ];linarith only [gap]
  have ξhi:ξ<1+log k-b:=by dsimp only [ξ];linarith only [gap]
  obtain ⟨_,_,gate⟩:=scaled kp b
  obtain ⟨cap,samplesRoom⟩:=upperCap kp
  filter_upwards [gate,(leftBill kp b).eventually_const_lt ξhi,cap.eventually_gt_atTop ξ,samplesRoom]
    with x old left right size
  intro c small large
  have a:=old.1
  have cp:0<c:=by linarith only [a.margin,small]
  have valid:ThermalInputs (lambda k x) c:=by
    refine ⟨a.positive,a.logPos,a.deep,a.margin.trans small,?_⟩
    have q:=(le_div_iff₀ (show 0<2^16*log (lambda k x) by have :=a.logPos;positivity)).mp large
    linarith only [q]
  refine ⟨valid,max_le (by linarith only [size,large]) ((le_max_right _ _).trans old.2),?_⟩
  have band:=billBetween a small large left.le right.le
  have excess:=(le_div_iff₀ cp).mp (band.trans (billPaid valid))
  apply (log_lt_log_iff (mul_pos (mul_pos (exp_pos _) cp) (exp_pos _)) (by positivity)).mp
  rw [log_mul (mul_pos (exp_pos _) cp).ne' (exp_pos _).ne',log_exp]
  change log (samples x*c)+δ*c<_
  linarith only [excess,mul_lt_mul_of_pos_right ξlo cp]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
