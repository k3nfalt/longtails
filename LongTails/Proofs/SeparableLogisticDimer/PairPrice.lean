import LongTails.Proofs.SeparableLogisticDimer.PairGeometry
open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedBudget
namespace LongTails.Proofs.SeparableLogisticDimer.Pair
noncomputable section

lemma termPrice (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε){k:ℕ}
    (c:ℝ)(eqc:c=(p.R/p.γ)^2)(cm:16/5≤c)(cu:c≤64)
    (suit:let b:ℝ:=k*(c-1)-4; let s:=4*k/(b+sqrt (b^2-16*c)); 4*sqrt c≤b ∧ 0<s ∧ s≤999/1000):
    log (1/((p.n:ℝ)*p.ε))/12≤1000+400*(term p 2 k:ℝ):=by
  let n:ℝ:=p.n
  let S:=log (1/(n*p.ε))/12
  let b:ℝ:=k*(c-1)-4
  let s:=4*k/(b+sqrt (b^2-16*c))
  let a:=1-s
  let Q:ℝ:=(1/(2*n*p.ε))^(1/100:ℝ)
  let D:=1024*max 2 (max (c/2) (1/a))
  let V:=Q/D
  have np:0<n:=by dsimp only [n];exact_mod_cast p.n.pos
  have cp:0<c:=by linarith only [cm]
  obtain ⟨fit,sp,small⟩:=suit
  change 4*sqrt c≤b at fit
  change 0<s at sp
  change s≤999/1000 at small
  have al:1/1000≤a:=by dsimp only [a];linarith only [small]
  have ap:0<a:=by linarith only [al]
  have a1:a<1:=by dsimp only [a];linarith only [sp]
  have inv:1<1/a:=(one_lt_div ap).mpr a1
  have cheap:1/a≤1000:=(div_le_iff₀ ap).mpr (by linarith only [al])
  have lp:0<log (1/a):=log_pos inv
  have cap:log (1/a)≤8:=by
    have hh:=log_le_log (zero_lt_one.trans inv) (cheap.trans (by norm_num: (1000:ℝ)≤2^10))
    rw [log_pow] at hh;norm_num only [Nat.cast_ofNat] at hh;linarith only [hh,log_two_lt_d9]
  have dh: D≤2^20:=by
    dsimp only [D]
    have h:max 2 (max (c/2) (1/a))≤1000:=max_le (by norm_num) (max_le (by linarith only [cu]) cheap)
    rw [show (2:ℝ)^20=1048576 by norm_num];linarith only [h]
  have dp:0<D:=by dsimp only [D];positivity
  have dlog:=log_le_log dp dh
  rw [log_pow] at dlog;norm_num only [Nat.cast_ofNat] at dlog
  have qp:0<Q:=Real.rpow_pos_of_pos (by positivity) _
  have vp:0<V:=div_pos qp dp
  have eq:log V=(12*S-log 2)/100-log D:=by
    dsimp only [V,Q,S]
    rw [log_div qp.ne' dp.ne',log_rpow (by positivity),show 1/(2*n*p.ε)=(1/(n*p.ε))/2 by ring,
        log_div (by positivity) (by norm_num)];ring
  by_cases late:1000≤S
  · have lv:S/20≤log V:=by linarith only [dlog,eq,late,log_two_lt_d9]
    have m:S/400≤min (V/2) (log V/(2*log (1/a))):=le_min
      (by linarith only [log_le_sub_one_of_pos vp,lv,late]) ((le_div_iff₀ (by positivity)).mpr (by
        nlinarith only [lv,late,mul_le_mul_of_nonneg_left cap (show 0≤S by linarith only [late])]))
    have sign:4*(p.R/p.γ)≤b:=by simpa only [eqc,sqrt_sq (div_pos rp gp).le] using fit
    change S≤1000+400*(term p 2 k:ℝ)
    unfold term
    simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,Nat.cast_one,show ((2:ℝ)-1)=1 by norm_num,rpow_one,div_one,pow_one,←eqc]
    simp only [show (2:ℝ)*2=4 by norm_num,show (4:ℝ)*2^2=16 by norm_num]
    rw [ite_eq_left]
    · change S≤1000+400*((max 1 ⌊min (V/2) (log V/(2*1*log (1/a)))⌋₊-1:ℕ):ℝ)
      rw [mul_one]
      let r:=⌊min (V/2) (log V/(2*log (1/a)))⌋₊
      have f:=Nat.lt_floor_add_one (min (V/2) (log V/(2*log (1/a))))
      have z:r≤(max 1 r-1)+1:=by omega
      have out: (r:ℝ)≤((max 1 r-1:ℕ):ℝ)+1:=by exact_mod_cast z
      change S≤1000+400*((max 1 r-1:ℕ):ℝ)
      change _<(r:ℝ)+1 at f
      linarith only [out,f,m]
    · exact ⟨sign,show s<1 by linarith only [small]⟩
  · change S≤_
    linarith only [lt_of_not_ge late,Nat.cast_nonneg (α:=ℝ) (term p 2 k)]
end
end LongTails.Proofs.SeparableLogisticDimer.Pair
