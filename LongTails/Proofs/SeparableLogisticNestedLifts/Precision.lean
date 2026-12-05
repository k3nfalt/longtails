import LongTails.Proofs.SeparableLogisticNestedLifts.Execution

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section
set_option exponentiation.threshold 2048

lemma high {p:Params} (hn:(p.n:ℕ)=9) {d g B:ℝ} (big:(10:ℝ)^500≤d)
    (gp:0<g) (rp:0<p.R) (gam:p.R*g=p.γ) (fee:d*g^2=1) (gap:9*p.ε<1/d^12)
    (hot:ThermalResolution.heat (d^20)≤B) (T:ℕ) (time:(T:ℝ)≤d^5/10^1425):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[t] 0):=by
  let c:=d/10^200
  let v:=c/10^200
  have dp:0<d:=by linarith only [big]
  have large:(10:ℝ)^100≤v:=by dsimp only [v,c];norm_num at big ⊢;linarith only [big]
  have cp:0<c:=by dsimp only [c];positivity
  have vc:v≤c:=div_le_self cp.le (by norm_num)
  have cd:c≤d:=div_le_self dp.le (by norm_num)
  obtain ⟨w,len,nv,vn⟩:=chooseCalendarAt large (le_refl v)
  have kp:0<epochs w.δ:=by
    by_contra! lo
    have r:=(SeparableLogisticThreeSampleTime.rounds w.scale.core.pos w.scale.core.tiny).1
    rw [Nat.le_zero.mp lo] at r;norm_num at r
  have pp:0<pairs w.δ 16384:=by dsimp only [pairs];exact Nat.ceil_pos.mpr (by positivity [w.scale.core.pos])
  have life:=liftedTime large vc w len nv pp
  have small:c=10^200*v:=by dsimp only [v];ring
  have huge:d=10^200*c:=by dsimp only [c];ring
  have cheap:1≤c:=by linarith only [vc,large]
  have dh:1≤d:=by linarith only [big]
  have le:c^12≤d^20:=(pow_le_pow_left₀ cp.le cd 12).trans (pow_le_pow_right₀ dh (by decide))
  have h:ThermalResolution.heat (resolution c)≤B:=by
    apply le_trans _ hot
    change ThermalResolution.heat (c^12)≤ThermalResolution.heat (d^20)
    have lg:=Real.log_le_log (pow_pos cp 12) le
    apply mul_le_mul le _ _ (pow_nonneg dp.le 20)
    · linarith only [lg]
    · linarith only [Real.log_nonneg (one_le_pow₀ (n:=12) cheap)]
  let e:Env:=⟨w.δ,w.r,w.N,w.burn,epochs w.δ,pairs w.δ 16384,noise w.δ 16384,Shooting.resolution v v,v,c,d,B⟩
  have Z:Data e:=⟨⟨w.scale,large,small.ge,vn,nv,kp,pp,h,rfl,w.high,life.2.2⟩,small,huge,w.integer,hot⟩
  obtain ⟨x,A⟩:=Z.matched ⟨w.odd,w.term,w.live⟩
  have mass:v^3/10^24≤(e.C:ℝ):=life.1
  have ic:c≤2*(e.L:ℝ):=by linarith only [show 9*c/5≤(e.L:ℝ) from Nat.le_ceil _,cp]
  have oc:d≤2*(e.M:ℝ):=by linarith only [show 9*d/5≤(e.M:ℝ) from Nat.le_ceil _,dp]
  have du:(e.C*(2*e.L)*(2*e.M))≤e.horizon:=Nat.le_add_left _ _
  have raw:(e.C:ℝ)*(2*(e.L:ℝ))*(2*(e.M:ℝ))≤(e.horizon:ℝ):=by exact_mod_cast du
  have m:=mul_le_mul (mul_le_mul mass ic cp.le (Nat.cast_nonneg _)) oc dp.le
    (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have bound:d^5/10^1425<v^3/10^24*c*d:=by
    dsimp only [v,c];ring_nf
    linarith only [pow_pos dp 5]
  exact A.miss hn gp rp gam fee gap T (Nat.cast_lt.mp (time.trans_lt (bound.trans_le (m.trans raw))))

lemma nine {p:Params} (hn:(p.n:ℕ)=9) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (below:p.ε<Real.log 2)
    {c:ℝ} (price:(p.R/p.γ)^2=c) (big:(10:ℝ)^500≤c) (risk:10*p.ε*c^12≤1)
    (η:ℝ) (rate:0<η) (T:ℕ) (tp:0<T)
    (time:(T:ℝ)≤c^5/10^1425) (trade:(T:ℝ)*(p.ε*c^19*(1+Real.log c))≤1/10^7) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have rn:(p.n:ℝ)=9:=by exact_mod_cast hn
  have cp:0<c:=by linarith only [big]
  have c1:1≤c:=by linarith only [big]
  have bp:0<B:=by dsimp only [B];rw [rn];positivity
  have eq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  have fee:c*g^2=1:=by rw [←price];dsimp only [g];field_simp
  have gam:p.R*g=p.γ:=by dsimp only [g];field_simp
  have gpos:0<g:=div_pos gp rp
  have gap:9*p.ε<1/c^12:=by
    apply (lt_div_iff₀ (pow_pos cp 12)).mpr
    exact (mul_lt_mul_of_pos_right (by linarith only [ep] : 9*p.ε<10*p.ε) (pow_pos cp 12)).trans_le risk
  rw [←eq]
  by_cases hot:ThermalResolution.heat (c^20)≤B
  · exact high hn big gpos rp gam fee gap hot T time
  · have upper:B≤c^20*(16+160*Real.log c):=by
      apply (le_of_not_ge hot).trans
      simp only [ThermalResolution.heat,Real.log_pow,Nat.cast_ofNat]
      ring_nf;exact le_rfl
    have log0:=Real.log_nonneg c1
    let F:=c^19*(1+Real.log c)
    have f1:1≤F:=by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) (by linarith only [log0])
    have ub:2*B*g^2≤320*F:=by
      have u:=mul_le_mul_of_nonneg_right upper (sq_nonneg g)
      have id:c^20*g^2=c^19:=by calc
        c^20*g^2=c^19*(c*g^2):=by ring
        _=c^19:=by rw [fee,mul_one]
      have eq:(c^20*(16+160*Real.log c))*g^2=c^19*(16+160*Real.log c):=by
        rw [←id];ring
      rw [eq] at u
      dsimp only [F];nlinarith only [u,pow_nonneg cp.le 19]
    have scale:1+2*B*g^2≤321*F:=by linarith only [f1,ub]
    apply atFifthPowerStep (k:=8) (by omega) (by decide) (by linarith only [big] : 100000≤c) gpos fee rp gam
      bp ep below T tp (time.trans (div_le_self (pow_nonneg cp.le 5) (by norm_num)))
    rw [rn]
    have u:=mul_le_mul_of_nonneg_left scale (show 0≤9*p.ε*T by positivity)
    have eq₁:9*p.ε*T*(321*F)=2889*((T:ℝ)*(p.ε*c^19*(1+Real.log c))):=by dsimp only [F];ring
    linarith only [u,eq₁,trade]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair
noncomputable section
set_option exponentiation.threshold 2048
lemma padded {p:Params} (hn:9<(p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    {c v:ℝ} (price:(p.R/p.γ)^2=c) (large:(10:ℝ)^500≤v) (room:v≤c/2)
    (risk:20*p.ε*v^12≤1) (trade:p.ε*v^25*(1+Real.log v)≤c)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) (time:(T:ℝ)≤v^5/10^1425) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  have vp:0<v:=by linarith only [large]
  have v1:1≤v:=by linarith only [large]
  have cut:2*p.ε<Real.log 2:=by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=12) v1) ep.le,risk,Real.log_two_gt_d9]
  let A:=ThermalResolution.heat (v^20)
  let h:=η*p.R^2/9
  by_cases hot:2*A≤h
  · apply SeparableLogisticVariablePadding.realize 9 (by decide) hn rp gp ep v v1
      (by rw [price];linarith only [room,v1]) η pos T
    dsimp only
    intro _ α lo _
    let q:Params:=⟨9,2*p.ε,p.R/Real.sqrt v,p.R⟩
    let g:=(Real.sqrt v)⁻¹
    let B:=α*p.R^2/9
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr vp)
    have gc:v*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt vp.le,mul_inv_cancel₀ vp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt v)⁻¹=p.R/Real.sqrt v;rw [div_eq_mul_inv]
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/9)*9/p.R^2=α;field_simp
    have heat:A≤B:=by dsimp only [B,h] at *;nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg p.R),hot]
    have gap:9*q.ε<1/v^12:=by
      rw [lt_div_iff₀ (pow_pos vp 12)]
      change 9*(2*p.ε)*v^12<1
      nlinarith only [risk,mul_pos ep (pow_pos vp 12)]
    obtain ⟨I,H⟩:=high (p:=q) rfl large gp' rp hg gc gap heat T time
    rw [step] at H
    exact ⟨I,H T le_rfl⟩
  · let C:=c/2
    have C1:1≤C:=v1.trans room
    have Cp:0<C:=zero_lt_one.trans_le C1
    apply SeparableLogisticVariablePadding.realize 9 (by decide) hn rp gp ep C C1
      (by rw [price];change c/2+1≤c;change 1≤c/2 at C1;linarith only [C1]) η pos T
    dsimp only
    intro _ α lo hi
    let q:Params:=⟨9,2*p.ε,p.R/Real.sqrt C,p.R⟩
    let g:=(Real.sqrt C)⁻¹
    let B:=α*p.R^2/9
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr Cp)
    have gc:C*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt Cp.le,mul_inv_cancel₀ Cp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt C)⁻¹=p.R/Real.sqrt C;rw [div_eq_mul_inv]
    have ap:0<α:=by linarith only [lo,pos]
    have bp:0<B:=by dsimp [B];positivity
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/9)*9/p.R^2=α;field_simp
    have Bu:B≤2*A:=by dsimp only [B,h] at *;linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg p.R),not_le.mp hot]
    have upper:A≤160*v^20*(1+Real.log v):=by
      dsimp only [A,ThermalResolution.heat]
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat];nlinarith only [pow_nonneg vp.le 20]
    have tu:(T:ℝ)≤C^5:=(time.trans (div_le_self (by positivity) (by norm_num))).trans (pow_le_pow_left₀ vp.le room 5)
    have e4:p.ε*v^5≤1:=by
      nlinarith only [risk,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v1 (show 5≤12 by decide)) ep.le,mul_nonneg ep.le (pow_nonneg vp.le 12)]
    have te:(T:ℝ)*p.ε≤1/10^1425:=by nlinarith only [mul_le_mul_of_nonneg_right time ep.le,e4]
    have β:(T:ℝ)*p.ε*B≤320*c/10^1425:=by
      have a:=mul_le_mul (mul_le_mul_of_nonneg_right time ep.le) (Bu.trans (mul_le_mul_of_nonneg_left upper (by norm_num))) bp.le (mul_nonneg (by positivity) ep.le)
      nlinarith only [a,trade]
    have cg:c*g^2=2:=by change c/2*g^2=1 at gc;linarith only [gc]
    have pay:(9*q.ε)*T*(1+2*B*g^2)≤1/1000:=by
      change (9*(2*p.ε))*T*(1+2*B*g^2)≤_
      nlinarith only [mul_le_mul_of_nonneg_right β (sq_nonneg g),te,cg]
    obtain ⟨I,H⟩:=atFifthPowerStep (p:=q) (k:=8) rfl (by decide)
      (by change 100000≤c/2;linarith only [large,room] : 100000≤C) gp' gc rp hg bp
      (mul_pos (by norm_num) ep) cut T tp tu pay
    rw [step] at H
    exact ⟨I,H T le_rfl⟩

lemma precision {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) :
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    T≤(if (p.n:ℕ)=9 ∧ 10^500≤c then ⌊min (c^5/10^1425) (1/(10^8*c^19*E))⌋₊
      else if 9<(p.n:ℕ) ∧ p.ε≤1/4 then
        let v:=min (c/2) ((c/E)^(1/(25:ℝ)))
        if 10^500≤v then ⌊v^5/10^1425⌋₊ else 0
      else 0) → ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  intro c E paid
  split at paid
  next ok=>
    have cp:0<c:=by linarith only [ok.2]
    have l:1≤1+Real.log c:=by linarith only [Real.log_nonneg (show 1≤c by linarith only [ok.2])]
    have den:0<10^8*c^19*E:=by dsimp only [E];positivity [show 0<1+Real.log c by linarith only [l]]
    have limit:0≤min (c^5/10^1425) (1/(10^8*c^19*E)):=le_min (by positivity) (one_div_pos.mpr den).le
    have bound:=(Nat.cast_le.mpr paid).trans (Nat.floor_le limit)
    obtain ⟨time,thermal⟩:=le_min_iff.mp bound
    have cond:=(le_div_iff₀ den).mp thermal
    have trade:(T:ℝ)*(p.ε*c^19*(1+Real.log c))≤1/10^8:=by dsimp only [E] at cond;nlinarith only [cond]
    have c1:1≤c^19:=one_le_pow₀ (by linarith only [ok.2])
    have T1:1≤(T:ℝ):=by exact_mod_cast tp
    have seed:1≤(T:ℝ)*c^19*(1+Real.log c):=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le T1 c1) l
    have eu:p.ε≤1/4:=by nlinarith only [mul_le_mul_of_nonneg_right seed ep.le,trade]
    by_cases risk:10*p.ε*c^12≤1
    · obtain ⟨I,miss⟩:=nine ok.1 rp gp ep (by linarith only [eu,Real.log_two_gt_d9]) rfl ok.2 risk η pos T tp time
        (trade.trans (by norm_num))
      exact ⟨I,miss T le_rfl⟩
    · have bad:=not_le.mp risk
      have order:c^12≤c^19:=pow_le_pow_right₀ (by linarith only [ok.2]) (by decide)
      have one:1≤(T:ℝ)*(1+Real.log c):=one_le_mul_of_one_le_of_one_le T1 l
      have lim:=mul_le_mul_of_nonneg_right one (show 0≤p.ε*c^19 by positivity)
      nlinarith only [bad,lim,trade,mul_le_mul_of_nonneg_left order ep.le]
  next _=>
    split at paid
    next ok=>
      dsimp only at paid
      split at paid
      next large=>
        let v:=min (c/2) ((c/E)^(1/(25:ℝ)))
        change (10:ℝ)^500≤v at large
        have vp:0<v:=by linarith only [large]
        have room:v≤c/2:=min_le_left ..
        have cv:v≤c:=by linarith only [room,vp]
        have c1:1≤c:=by linarith only [large,cv]
        have l:1≤1+Real.log c:=by linarith only [Real.log_nonneg c1]
        have ep₀:0<E:=by dsimp only [E];positivity [show 0<1+Real.log c by linarith only [l]]
        have xp:0<c/E:=div_pos (by linarith only [c1]) ep₀
        have root:v≤(c/E)^(1/(25:ℝ)):=min_le_right ..
        have val:((c/E)^(1/(25:ℝ)))^25=c/E:=by
          rw [one_div];exact Real.rpow_inv_natCast_pow xp.le (by decide : (25:ℕ)≠0)
        have upper:=mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ vp.le root 25).trans_eq val) ep₀.le
        rw [div_mul_cancel₀ _ ep₀.ne'] at upper
        have bound:p.ε*v^25*(1+Real.log c)≤c:=by dsimp only [E] at upper;linarith only [upper,show p.ε*v^25*(1+Real.log c)=v^25*(p.ε*(1+Real.log c)) by ring]
        have time:(T:ℝ)≤v^5/10^1425:=(Nat.cast_le.mpr paid).trans (Nat.floor_le (by positivity))
        by_cases risk:20*p.ε*v^12≤1
        · apply padded ok.1 rp gp ep rfl large room risk _ η pos T tp time
          exact (mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_log vp cv] : 1+Real.log v≤1+Real.log c)
            (by positivity)).trans bound
        · apply SeparableLogisticPairExtension.coarse (by omega) rp gp ep ok.2 rfl (by linarith only [cv,large]) η pos T
          have f:=le_mul_of_one_le_right (show 0≤p.ε*v^25 by positivity) l
          have grow:=mul_le_mul_of_nonneg_right (le_of_not_ge risk) (pow_nonneg vp.le 13)
          have spend:v^5≤20*c:=by nlinarith only [f,bound,grow,pow_le_pow_right₀ (by linarith only [large]:1≤v) (show 5≤13 by decide)]
          linarith only [time,spend,c1]
      next _=>omega
    next _=>omega

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine
