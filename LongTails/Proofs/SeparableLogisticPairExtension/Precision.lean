import LongTails.Proofs.SeparableLogisticPairExtension.Execution
import LongTails.Proofs.SeparableLogisticPairExtension.Clock
import LongTails.Proofs.SeparableLogisticNestedPair.FiveIntermediate
import LongTails.Proofs.SeparableLogisticVariablePadding
import LongTails.Proofs.SeparableLogisticCoarseInstance

namespace LongTails.Proofs.SeparableLogisticPairExtension

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section
set_option exponentiation.threshold 1024

lemma highSeven {p:Params} (hn:(p.n:ℕ)=7) {c g B:ℝ} (big:(10:ℝ)^300≤c)
    (gpos:0<g) (rp:0<p.R) (gam:p.R*g=p.γ) (fee:c*g^2=1) (gap:7*p.ε<1/resolution c)
    (hot:ThermalResolution.heat (resolution c)≤B) (T:ℕ) (time:(T:ℝ)≤c^4/10^625) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[t] 0) := by
  let v:=c/10^200
  have cp:0<c:=by linarith only [big]
  have large:(10:ℝ)^100≤v:=by dsimp only [v];norm_num at big ⊢;linarith only [big]
  have vc:v≤c:=div_le_self cp.le (by norm_num)
  obtain ⟨w,len,nv,vn⟩:=chooseCalendarAt large (le_refl v)
  have kp:0<epochs w.δ:=by
    by_contra! e
    have q:=(SeparableLogisticThreeSampleTime.rounds w.scale.core.pos w.scale.core.tiny).1
    rw [Nat.le_zero.mp e] at q;norm_num at q
  have pp:0<pairs w.δ 16384:=by dsimp only [pairs];exact Nat.ceil_pos.mpr (by positivity [w.scale.core.pos])
  have horizon:=liftedTime large vc w len nv pp
  have pay:(10:ℝ)^200*v≤c:=by dsimp only [v];ring_nf;exact le_rfl
  have Z:Family.Parameters w.δ w.r v c B (noise w.δ 16384) (Shooting.resolution v v) w.N w.burn
      (epochs w.δ) (pairs w.δ 16384):=
    ⟨w.scale,large,pay,vn,nv,kp,pp,hot,rfl,w.high,horizon.2.2⟩
  obtain ⟨x,M⟩:=Z.matched w.integer w.odd w.term w.live
  have bound:c^4/10^625<c*v^3/10^24:=by
    dsimp only [v]
    rw [div_pow]
    have pos:=pow_pos cp 4
    linarith only [pos,show c*c^3=c^4 by ring]
  exact M.miss hn gpos rp gam fee gap T (Nat.cast_lt.mp (time.trans_lt (bound.trans_le horizon.2.1)))

lemma seven {p:Params} (hn:(p.n:ℕ)=7) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (below:p.ε<Real.log 2)
    {c:ℝ} (price:(p.R/p.γ)^2=c) (big:(10:ℝ)^300≤c) (risk:8*p.ε*c^12≤1)
    (η:ℝ) (rate:0<η) (T:ℕ) (tp:0<T)
    (time:(T:ℝ)≤c^4/10^625) (trade:(T:ℝ)*(p.ε*c^11*(1+Real.log c))≤1/10^7) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have rn:(p.n:ℝ)=7:=by exact_mod_cast hn
  have cp:0<c:=by linarith only [big]
  have c1:1≤c:=by linarith only [big]
  have bp:0<B:=by dsimp only [B];rw [rn];positivity
  have eq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  have fee:c*g^2=1:=by rw [←price];dsimp only [g];field_simp
  have gam:p.R*g=p.γ:=by dsimp only [g];field_simp
  have gpos:0<g:=div_pos gp rp
  have gap:7*p.ε<1/resolution c:=by
    apply (lt_div_iff₀ (pow_pos cp 12)).mpr
    exact (mul_lt_mul_of_pos_right (by linarith only [ep] : 7*p.ε<8*p.ε) (pow_pos cp 12)).trans_le risk
  rw [←eq]
  by_cases hot:ThermalResolution.heat (resolution c)≤B
  · exact highSeven hn big gpos rp gam fee gap hot T time
  · have upper:B≤c^12*(16+96*Real.log c):=by
      apply (le_of_not_ge hot).trans
      simp only [ThermalResolution.heat,resolution,Real.log_pow,Nat.cast_ofNat]
      ring_nf;exact le_rfl
    have log0:=Real.log_nonneg c1
    let F:=c^11*(1+Real.log c)
    have f1:1≤F:=by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) (by linarith only [log0])
    have ub:2*B*g^2≤192*F:=by
      have u:=mul_le_mul_of_nonneg_right upper (sq_nonneg g)
      have id:c^12*g^2=c^11:=by calc
        c^12*g^2=c^11*(c*g^2):=by ring
        _=c^11:=by rw [fee,mul_one]
      have eq:(c^12*(16+96*Real.log c))*g^2=c^11*(16+96*Real.log c):=by
        rw [←id];ring
      rw [eq] at u
      dsimp only [F];nlinarith only [u,pow_nonneg cp.le 11]
    have scale:1+2*B*g^2≤193*F:=by linarith only [f1,ub]
    apply atPolynomialStep (k:=6) (by omega) (by decide) (by linarith only [big] : 100000≤c) gpos fee rp gam
      bp ep below T tp (time.trans (div_le_self (pow_nonneg cp.le 4) (by norm_num)))
    rw [rn]
    have u:=mul_le_mul_of_nonneg_left scale (show 0≤7*p.ε*T by positivity)
    have eq₁:7*p.ε*T*(193*F)=1351*((T:ℝ)*(p.ε*c^11*(1+Real.log c))):=by dsimp only [F];ring
    linarith only [u,eq₁,trade]

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair
noncomputable section
set_option exponentiation.threshold 1024

lemma padded {p:Params} (hn:7<(p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    {c v:ℝ} (price:(p.R/p.γ)^2=c) (large:(10:ℝ)^300≤v) (room:v≤c/2)
    (risk:16*p.ε*v^12≤1) (trade:p.ε*v^16*(1+Real.log v)≤c)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) (time:(T:ℝ)≤v^4/10^625) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  have vp:0<v:=by linarith only [large]
  have v1:1≤v:=by linarith only [large]
  have cut:2*p.ε<Real.log 2:=by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=12) v1) ep.le,risk,Real.log_two_gt_d9]
  let A:=ThermalResolution.heat (resolution v)
  let h:=η*p.R^2/7
  by_cases hot:2*A≤h
  · apply SeparableLogisticVariablePadding.realize 7 (by decide) hn rp gp ep v v1
      (by rw [price];linarith only [room,v1]) η pos T
    dsimp only
    intro _ α lo _
    let q:Params:=⟨7,2*p.ε,p.R/Real.sqrt v,p.R⟩
    let g:=(Real.sqrt v)⁻¹
    let B:=α*p.R^2/7
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr vp)
    have gc:v*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt vp.le,mul_inv_cancel₀ vp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt v)⁻¹=p.R/Real.sqrt v;rw [div_eq_mul_inv]
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/7)*7/p.R^2=α;field_simp
    have heat:A≤B:=by dsimp only [B,h] at *;nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg p.R),hot]
    have gap:7*q.ε<1/resolution v:=by
      change 7*q.ε<1/v^12
      rw [lt_div_iff₀ (pow_pos vp 12)]
      change 7*(2*p.ε)*v^12<1
      nlinarith only [risk,mul_pos ep (pow_pos vp 12)]
    obtain ⟨I,H⟩:=highSeven (p:=q) rfl large gp' rp hg gc gap heat T time
    rw [step] at H
    exact ⟨I,H T le_rfl⟩
  · let C:=c/2
    have C1:1≤C:=v1.trans room
    have Cp:0<C:=zero_lt_one.trans_le C1
    apply SeparableLogisticVariablePadding.realize 7 (by decide) hn rp gp ep C C1
      (by rw [price];change c/2+1≤c;change 1≤c/2 at C1;linarith only [C1]) η pos T
    dsimp only
    intro _ α lo hi
    let q:Params:=⟨7,2*p.ε,p.R/Real.sqrt C,p.R⟩
    let g:=(Real.sqrt C)⁻¹
    let B:=α*p.R^2/7
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr Cp)
    have gc:C*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt Cp.le,mul_inv_cancel₀ Cp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt C)⁻¹=p.R/Real.sqrt C;rw [div_eq_mul_inv]
    have ap:0<α:=by linarith only [lo,pos]
    have bp:0<B:=by dsimp [B];positivity
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/7)*7/p.R^2=α;field_simp
    have Bu:B≤2*A:=by dsimp only [B,h] at *;linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg p.R),not_le.mp hot]
    have upper:A≤96*v^12*(1+Real.log v):=by
      dsimp only [A,ThermalResolution.heat,resolution]
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat];nlinarith only [pow_nonneg vp.le 12]
    have tu:(T:ℝ)≤C^4:=(time.trans (div_le_self (by positivity) (by norm_num))).trans (pow_le_pow_left₀ vp.le room 4)
    have e4:p.ε*v^4≤1:=by
      nlinarith only [risk,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v1 (show 4≤12 by decide)) ep.le,mul_nonneg ep.le (pow_nonneg vp.le 12)]
    have te:(T:ℝ)*p.ε≤1/10^625:=by nlinarith only [mul_le_mul_of_nonneg_right time ep.le,e4]
    have β:(T:ℝ)*p.ε*B≤192*c/10^625:=by
      have a:=mul_le_mul (mul_le_mul_of_nonneg_right time ep.le) (Bu.trans (mul_le_mul_of_nonneg_left upper (by norm_num))) bp.le (mul_nonneg (by positivity) ep.le)
      nlinarith only [a,trade]
    have cg:c*g^2=2:=by change c/2*g^2=1 at gc;linarith only [gc]
    have pay:(7*q.ε)*T*(1+2*B*g^2)≤1/1000:=by
      change (7*(2*p.ε))*T*(1+2*B*g^2)≤_
      nlinarith only [mul_le_mul_of_nonneg_right β (sq_nonneg g),te,cg]
    obtain ⟨I,H⟩:=atPolynomialStep (p:=q) (k:=6) rfl (by decide)
      (by change 100000≤c/2;linarith only [large,room] : 100000≤C) gp' gc rp hg bp
      (mul_pos (by norm_num) ep) cut T tp tu pay
    rw [step] at H
    exact ⟨I,H T le_rfl⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
noncomputable section
set_option exponentiation.threshold 1024

private lemma coarse {p:Params} (hn:2≤(p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (small:p.ε≤1/4)
    {c:ℝ} (price:(p.R/p.γ)^2=c) (large:100≤c) (η:ℝ) (pos:0<η) (T:ℕ) (cap:(T:ℝ)≤c/10^7) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  have cr:8≤p.R/p.γ:=by
    by_contra! bad
    have s:=pow_le_pow_left₀ (div_nonneg rp.le gp.le) bad.le 2
    nlinarith only [s,large,price]
  have g:p.γ/p.R≤1/8:=by
    rw [div_le_div_iff₀ rp (by norm_num)]
    linarith only [(le_div_iff₀ gp).mp cr]
  apply SeparableLogisticCoarseInstance.exists_coarse p hn gp rp g (by linarith only [small,Real.log_two_gt_d9]) ep η pos T
  rw [price]
  have l:1/4≤Real.log 2-p.ε:=by linarith only [small,Real.log_two_gt_d9]
  linarith only [cap,mul_le_mul_of_nonneg_right l (by linarith only [large] : 0≤c),large]

lemma precision {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) :
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    T≤(if (p.n:ℕ)=7 ∧ 10^300≤c then ⌊min (c^4/10^625) (1/(10^8*c^11*E))⌋₊
      else if 7<(p.n:ℕ) ∧ p.ε≤1/4 then
        let v:=min (c/2) ((c/E)^(1/(16:ℝ)))
        if 10^300≤v then ⌊v^4/10^625⌋₊ else 0
      else 0) → ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  intro c E paid
  split at paid
  next ok=>
    have cp:0<c:=by linarith only [ok.2]
    have l:1≤1+Real.log c:=by linarith only [Real.log_nonneg (show 1≤c by linarith only [ok.2])]
    have den:0<10^8*c^11*E:=by dsimp only [E];positivity [show 0<1+Real.log c by linarith only [l]]
    have limit:0≤min (c^4/10^625) (1/(10^8*c^11*E)):=le_min (by positivity) (one_div_pos.mpr den).le
    have bound:=(Nat.cast_le.mpr paid).trans (Nat.floor_le limit)
    obtain ⟨time,thermal⟩:=le_min_iff.mp bound
    have cond:=(le_div_iff₀ den).mp thermal
    have trade:(T:ℝ)*(p.ε*c^11*(1+Real.log c))≤1/10^8:=by dsimp only [E] at cond;nlinarith only [cond]
    have c1:1≤c^11:=one_le_pow₀ (by linarith only [ok.2])
    have T1:1≤(T:ℝ):=by exact_mod_cast tp
    have seed:1≤(T:ℝ)*c^11*(1+Real.log c):=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le T1 c1) l
    have eu:p.ε≤1/4:=by nlinarith only [mul_le_mul_of_nonneg_right seed ep.le,trade]
    by_cases risk:8*p.ε*c^12≤1
    · obtain ⟨I,miss⟩:=seven ok.1 rp gp ep (by linarith only [eu,Real.log_two_gt_d9]) rfl ok.2 risk η pos T tp time
        (trade.trans (by norm_num))
      exact ⟨I,miss T le_rfl⟩
    · apply coarse (by omega) rp gp ep eu rfl (by linarith only [ok.2]) η pos T
      have f:=le_mul_of_one_le_right (show 0≤(T:ℝ)*p.ε*c^11 by positivity) l
      have a:(T:ℝ)*p.ε*c^11≤1/10^8:=by nlinarith only [f,trade]
      have t:=mul_le_mul_of_nonneg_right (le_of_not_ge risk) (Nat.cast_nonneg T (α:=ℝ))
      nlinarith only [t,mul_le_mul_of_nonneg_right a cp.le,cp]
  next _=>
    split at paid
    next ok=>
      dsimp only at paid
      split at paid
      next large=>
        let v:=min (c/2) ((c/E)^(1/(16:ℝ)))
        change (10:ℝ)^300≤v at large
        have vp:0<v:=by linarith only [large]
        have room:v≤c/2:=min_le_left ..
        have cv:v≤c:=by linarith only [room,vp]
        have c1:1≤c:=by linarith only [large,cv]
        have l:1≤1+Real.log c:=by linarith only [Real.log_nonneg c1]
        have ep₀:0<E:=by dsimp only [E];positivity [show 0<1+Real.log c by linarith only [l]]
        have xp:0<c/E:=div_pos (by linarith only [c1]) ep₀
        have root:v≤(c/E)^(1/(16:ℝ)):=min_le_right ..
        have val:((c/E)^(1/(16:ℝ)))^16=c/E:=by
          rw [one_div];exact Real.rpow_inv_natCast_pow xp.le (by decide : (16:ℕ)≠0)
        have upper:=mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ vp.le root 16).trans_eq val) ep₀.le
        rw [div_mul_cancel₀ _ ep₀.ne'] at upper
        have bound:p.ε*v^16*(1+Real.log c)≤c:=by dsimp only [E] at upper;linarith only [upper,show p.ε*v^16*(1+Real.log c)=v^16*(p.ε*(1+Real.log c)) by ring]
        have time:(T:ℝ)≤v^4/10^625:=(Nat.cast_le.mpr paid).trans (Nat.floor_le (by positivity))
        by_cases risk:16*p.ε*v^12≤1
        · apply padded ok.1 rp gp ep rfl large room risk _ η pos T tp time
          exact (mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_log vp cv] : 1+Real.log v≤1+Real.log c)
            (by positivity)).trans bound
        · apply coarse (by omega) rp gp ep ok.2 rfl (by linarith only [cv,large]) η pos T
          have f:=le_mul_of_one_le_right (show 0≤p.ε*v^16 by positivity) l
          have spend:v^4≤16*c:=by nlinarith only [f,bound,mul_le_mul_of_nonneg_right (le_of_not_ge risk) (pow_nonneg vp.le 4)]
          linarith only [time,spend,c1]
      next _=>omega
    next _=>omega

end
end LongTails.Proofs.SeparableLogisticPairExtension
