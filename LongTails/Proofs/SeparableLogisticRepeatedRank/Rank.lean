import LongTails.Proofs.SeparableLogisticRepeatedBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedBudget
open Real
namespace LongTails.Proofs.SeparableLogisticRepeatedRank
lemma price {c r k:ℝ}(cm:16≤c)(r2:2≤r)(rc:r+4≤c)(k2:2*r≤k):
    let b:=k*(c-1)-2*r
    let s:=2*r*k/(b+sqrt (b^2-4*r^2*c))
    2*r*sqrt c≤b ∧ 0<s ∧ s≤1-1/c:=by
  intro b s
  have cp:0<c:=by linarith only [cm]
  have rp:0<r:=by linarith only [r2]
  have kp:0<k:=by linarith only [k2,rp]
  have cb:0≤c-4:=by linarith only [cm]
  have lo:k*(c-2)≤b:=by dsimp only [b];linarith only [k2]
  have b0:0<b:=lt_of_lt_of_le (mul_pos kp (by linarith only [cm])) lo
  have m4:=pow_le_pow_left₀ (show 0≤2*r by positivity) k2 2
  have bs:=pow_le_pow_left₀ (mul_nonneg kp.le (by linarith only [cm]:0≤c-2)) lo 2
  have gap:(k*(c-4))^2≤b^2-4*r^2*c:=by
    nlinarith only [bs,mul_le_mul_of_nonneg_right m4 cp.le,mul_nonneg (sq_nonneg k) (by linarith only [cm]:0≤3*c-12)]
  have z:=sqrt_le_sqrt gap
  rw [sqrt_sq (mul_nonneg kp.le cb)] at z
  have fit:2*r*sqrt c≤b:=by
    have sq:=Real.sq_sqrt cp.le
    have g:sqrt c≤c-2:=by nlinarith only [sq,cm,sq_nonneg (sqrt c-2)]
    exact (mul_le_mul k2 g (sqrt_nonneg _) kp.le).trans lo
  refine ⟨fit,div_pos (by positivity) (add_pos_of_pos_of_nonneg b0 (sqrt_nonneg _)),?_⟩
  have h:2*k*(c-3)≤b+sqrt (b^2-4*r^2*c):=by linarith only [lo,z]
  have sg:0≤1-1/c:=by have h:1/c≤1:=(div_le_one cp).mpr (by linarith only [cm]);linarith only [h]
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg b0 (sqrt_nonneg _))).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left h sg)
  have cr:2*r*k≤2*k*(c-4):=by nlinarith only [mul_le_mul_of_nonneg_right rc kp.le]
  apply cr.trans
  field_simp
  nlinarith only [kp.le]

lemma attained (p:Params){r k:ℕ}(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(r2:2≤r)
    (cm:16≤(p.R/p.γ)^2)(rc:(r:ℝ)+4≤(p.R/p.γ)^2)(k2:2*r≤k):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
    (⌊L/(4*c*log c)⌋₊-1)^(r-1)≤term p r k:=by
  intro n c L
  let b:ℝ:=k*(c-1)-2*r
  let s:ℝ:=2*r*k/(b+sqrt (b^2-4*(r:ℝ)^2*c))
  let a:ℝ:=(1-s)/((r:ℝ)-1)
  let Q:ℝ:=(1/(2*n*p.ε))^(1/100:ℝ)
  let den:=1024*max (r:ℝ) (max (c/r) (1/a))
  let V:=Q/den
  let d:=r-1
  have dv:0<d:=by dsimp only [d];omega
  have dr:(d:ℝ)=(r:ℝ)-1:=by dsimp only [d];rw [Nat.cast_sub (by omega)];norm_num
  have dp:0<(d:ℝ):=by exact_mod_cast dv
  have rr:2≤(r:ℝ):=by exact_mod_cast r2
  have r0:0<(r:ℝ):=by linarith only [rr]
  have r1:1≤(r:ℝ)-1:=by linarith only [rr]
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=by dsimp only [n];exact_mod_cast p.n.pos
  have kreal:2*(r:ℝ)≤(k:ℝ):=by exact_mod_cast k2
  obtain ⟨fit,sp,sc⟩:=price cm rr rc kreal
  change 2*(r:ℝ)*sqrt c≤b at fit
  change 0<s at sp
  change s≤1-1/c at sc
  have a0:0<a:=div_pos (by have :=one_div_pos.mpr cp;linarith only [sc,this]) (by linarith only [r1])
  have a1:a<1:=by dsimp only [a];rw [div_lt_one (by linarith only [r1])];linarith only [sp,r1]
  have inv:1/a≤c^2:=by
    dsimp only [a]
    rw [one_div_div]
    apply (div_le_iff₀ (by have :=one_div_pos.mpr cp;linarith only [sc,this])).mpr
    have h:=mul_le_mul_of_nonneg_left (show 1/c≤1-s by linarith only [sc]) (sq_nonneg c)
    have id:c^2*(1/c)=c:=by field_simp
    linarith only [h,id,rc]
  have lc:1≤log c:=by apply (le_log_iff_exp_le cp).mpr;linarith only [exp_one_lt_d9,cm]
  have la:0<log (1/a):=log_pos ((one_lt_div a0).mpr a1)
  have lmax:=log_le_log (one_div_pos.mpr a0) inv
  rw [show log (c^2)=2*log c by rw [log_pow];norm_num] at lmax
  have dc:den≤1024*c^2:=by
    dsimp only [den]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have cc:c≤c^2:=by nlinarith only [cm,sq_nonneg (c-1)]
    apply max_le (by linarith only [rc,cc])
    apply max_le ((div_le_self cp.le (by linarith only [rr])).trans cc) inv
  have den0:0<den:=by dsimp only [den];positivity
  have qp:0<Q:=rpow_pos_of_pos (by positivity) _
  have vp:=div_pos qp den0
  have ld:=log_le_log den0 dc
  have lq:log Q=log (1/(2*n*p.ε))/100:=by dsimp only [Q];rw [log_rpow (by positivity)];ring
  have lv:L≤log V:=by dsimp only [L,V];rw [log_div qp.ne' den0.ne',lq];linarith only [ld]
  have sign:2*(r:ℝ)*(p.R/p.γ)≤b:=by simpa only [c,sqrt_sq (div_pos rp gp).le] using fit
  unfold term
  dsimp only
  rw [ite_eq_left ⟨sign,by have :=one_div_pos.mpr cp;change s<1;linarith only [sc,this]⟩]
  change (⌊L/(4*c*log c)⌋₊-1)^d≤(max 1 ⌊min (V^(1/(d:ℝ))/2) (log V/(2*(d:ℝ)*log (1/a)))⌋₊-1)^d
  by_cases lp:0≤L
  · have dc':(d:ℝ)≤c:=by linarith only [dr,rc]
    have pr:0<4*c*log c:=mul_pos (by positivity) (by linarith only [lc])
    have lvp:0≤log V:=lp.trans lv
    apply Nat.pow_le_pow_left
    apply Nat.sub_le_sub_right
    apply le_trans _ (le_max_right ..)
    apply Nat.floor_le_floor
    apply le_min
    · have expbound:=Real.add_one_le_exp (log V/(d:ℝ))
      have ex:exp (log V/(d:ℝ))=V^(1/(d:ℝ)):=by rw [rpow_def_of_pos vp];congr 1;ring
      rw [ex] at expbound
      have denle:2*(d:ℝ)≤4*c*log c:=by nlinarith only [dc',mul_le_mul_of_nonneg_left lc cp.le,cp.le]
      have val:=div_le_div_of_nonneg_left lp (by positivity : 0<2*(d:ℝ)) denle
      have hd: L/(2*(d:ℝ))≤log V/(d:ℝ)/2:=by
        rw [show L/(2*(d:ℝ))=L/(d:ℝ)/2 by ring];exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right lv dp.le) (by norm_num)
      exact val.trans (hd.trans (by linarith only [expbound]))
    · have denle:2*(d:ℝ)*log (1/a)≤4*c*log c:=by
        nlinarith only [mul_le_mul dc' lmax la.le cp.le]
      exact (div_le_div_of_nonneg_left lp (by positivity) denle).trans (div_le_div_of_nonneg_right lv (by positivity))
  · rw [Nat.floor_eq_zero.mpr (by apply (div_lt_one (by positivity)).mpr;linarith only [lt_of_not_ge lp,show 0<4*c*log c from mul_pos (by positivity) (by linarith only [lc])])]
    simp [zero_pow (Nat.ne_of_gt dv)]
end LongTails.Proofs.SeparableLogisticRepeatedRank
