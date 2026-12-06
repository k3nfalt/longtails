import LongTails.Proofs.SeparableLogisticDimer.PairPrice

open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedBudget
namespace LongTails.Proofs.SeparableLogisticFiniteFace

lemma geometryAt {c k:ℝ}(k3:3≤k):
    let C:=2+(k+2)^2/(k^2-2)
    let b:=k*(c-1)-4
    let s:=4*k/(b+sqrt (b^2-16*c))
    C<c → 4*sqrt c≤b ∧ 0<s ∧ (c-C)/(2*c)≤1-s:=by
  intro C b s fit
  have kp:0<k:=by linarith only [k3]
  have kk:9≤k^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(3:ℝ)) k3 2]
  have den:0<k^2-2:=by linarith only [kk]
  have C2:2≤C:=by dsimp only [C];linarith only [div_nonneg (sq_nonneg (k+2)) den.le]
  have cp:0<c:=by linarith only [fit,C2]
  let q:=c-C
  have qp:0<q:=sub_pos.mpr fit
  have eq:k*b-2*c-2*k^2=(k^2-2)*q:=by
    dsimp only [b,q,C];field_simp [den.ne'];ring
  have pos:=mul_pos den qp
  have gate:4*sqrt c≤b:=by
    apply (le_of_mul_le_mul_left _ kp)
    nlinarith only [eq,pos,sq_nonneg (k-sqrt c),sq_sqrt cp.le]
  have bp:0<b:=lt_of_lt_of_le (mul_pos (by norm_num) (sqrt_pos.mpr cp)) gate
  have disc:0≤b^2-16*c:=by nlinarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num:0≤(4:ℝ)) (sqrt_nonneg c)) gate 2,sq_sqrt cp.le]
  have clear:=add_pos_of_pos_of_nonneg bp (sqrt_nonneg (b^2-16*c))
  let u:=1-q/(2*c)
  have du:(1-u)*(2*c)=q:=by dsimp only [u];field_simp;ring
  have u1:u≤1:=by dsimp only [u];linarith only [div_nonneg qp.le (by positivity:0≤2*c)]
  have up:0<u:=by
    dsimp only [u];apply sub_pos.mpr;apply (div_lt_one (by positivity)).mpr
    dsimp only [q];linarith only [C2,cp]
  have kb:k*b≤k^2*c:=by dsimp only [b];nlinarith only [kp.le,sq_nonneg k]
  have debt:(1-u)*(k*b)≤(k^2-2)*q:=by
    have z:=mul_le_mul_of_nonneg_left kb (sub_nonneg.mpr u1)
    have id:=congrArg (fun v:ℝ=>k^2*v) du
    nlinarith only [z,id,mul_le_mul_of_nonneg_right kk qp.le,qp.le]
  have poly:2*c*u^2-k*b*u+2*k^2≤0:=by
    nlinarith only [debt,eq,mul_nonneg cp.le (mul_nonneg (sub_nonneg.mpr u1) (show 0≤1+u by linarith only [up]))]
  have sign:=mul_nonneg up.le (sqrt_nonneg (b^2-16*c))
  have sq:(4*k-u*b)^2≤(u*sqrt (b^2-16*c))^2:=by
    rw [mul_pow,sq_sqrt disc]
    nlinarith only [poly]
  have rt:=le_of_pow_le_pow_left₀ (by decide: (2:ℕ)≠0) sign sq
  have su:s≤u:=(div_le_iff₀ clear).mpr (by linarith only [rt])
  refine ⟨gate,div_pos (by positivity) clear,?_⟩
  change q/(2*c)≤1-s
  dsimp only [u] at su;linarith only [su]

lemma transferPrice (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε){k:ℕ}(k3:3≤k):
    let c:=(p.R/p.γ)^2
    let C:=2+((k:ℝ)+2)^2/((k:ℝ)^2-2)
    let q:=min 1 (c-C)
    let z:=log (128/q)
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    C<c → c≤6 → S/z≤128*(1+(term p 2 k:ℝ)):=by
  intro c C q z S fit cu
  let n:ℝ:=p.n
  let b:ℝ:=k*(c-1)-4
  let s:=4*k/(b+sqrt (b^2-16*c))
  let a:=1-s
  let Q:ℝ:=(1/(2*n*p.ε))^(1/100:ℝ)
  let D:=1024*max 2 (max (c/2) (1/a))
  let V:=Q/D
  have np:0<n:=by dsimp only [n];exact_mod_cast p.n.pos
  have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
  have qp:0<q:=lt_min one_pos (sub_pos.mpr fit)
  have q1:q≤1:=min_le_left ..
  have qd:q≤c-C:=min_le_right ..
  obtain ⟨gate,sp,small⟩:=geometryAt (k:= (k:ℝ)) (by exact_mod_cast k3) fit
  change 4*sqrt c≤b at gate
  change 0<s at sp
  change (c-C)/(2*c)≤a at small
  have pos:0<a:=lt_of_lt_of_le (div_pos (sub_pos.mpr fit) (by positivity)) small
  have a1:a<1:=by dsimp only [a];linarith only [sp]
  have inv:1<1/a:=(one_lt_div pos).mpr a1
  have lp:0<log (1/a):=log_pos inv
  have aq:1/a≤12/q:=by
    rw [div_le_div_iff₀ pos qp]
    have z0:=(div_le_iff₀ (by positivity:0<2*c)).mp small
    nlinarith only [z0,qd,mul_le_mul_of_nonneg_right cu pos.le]
  have z1:1≤z:=by
    apply (le_log_iff_exp_le (by positivity)).mpr
    apply (le_div_iff₀ qp).mpr
    nlinarith only [exp_one_lt_d9,mul_le_mul_of_nonneg_left q1 (exp_pos 1).le]
  have zp:=zero_lt_one.trans_le z1
  have lcap:log (1/a)≤z:=log_le_log (one_div_pos.mpr pos) (aq.trans (div_le_div_of_nonneg_right (by norm_num) qp.le))
  have dh:D≤128*(128/q):=by
    dsimp only [D]
    have h:max 2 (max (c/2) (1/a))≤12/q:=by
      apply max_le ((le_div_iff₀ qp).mpr (by linarith only [q1])) (max_le _ aq)
      apply (le_div_iff₀ qp).mpr
      nlinarith only [cu,mul_le_mul_of_nonneg_left q1 cp.le]
    nlinarith only [mul_le_mul_of_nonneg_right h qp.le,qp,mul_div_cancel₀ (12:ℝ) qp.ne',div_pos (by norm_num:0<(1:ℝ)) qp,
      show 12/q=12*(1/q) by ring,show 128/q=128*(1/q) by ring,h]
  have dp:0<D:=by dsimp only [D];positivity
  have lowZ:log 128≤z:=log_le_log (by norm_num) ((le_div_iff₀ qp).mpr (by linarith only [q1]))
  have dlog:log D≤2*z:=by
    have hh:=log_le_log dp dh
    rw [show log (128*(128/q))=log 128+z by exact log_mul (by norm_num) (by positivity)] at hh
    linarith only [hh,lowZ]
  have qp':0<Q:=Real.rpow_pos_of_pos (by positivity) _
  have vp:0<V:=div_pos qp' dp
  have eq:log V=(12*S-log 2)/100-log D:=by
    dsimp only [V,Q,S,n]
    rw [log_div qp'.ne' dp.ne',log_rpow (by positivity),show 1/(2*(p.n:ℝ)*p.ε)=(1/((p.n:ℝ)*p.ε))/2 by ring,
        log_div (by positivity) (by norm_num)];ring
  by_cases late:64*z≤S
  · have lv:S/16≤log V:=by linarith only [dlog,eq,late,z1,log_two_lt_d9]
    let y:=S/(32*z)
    have sy:0≤S:=by linarith only [late,z1]
    have y0:0≤y:=div_nonneg sy (by positivity)
    have yden:y*(32*z)=S:=by dsimp only [y];field_simp
    have ysmall:32*y≤S:=by nlinarith only [yden,mul_le_mul_of_nonneg_left z1 y0]
    have m:y≤min (V/2) (log V/(2*log (1/a))):=le_min
      (by linarith only [log_le_sub_one_of_pos vp,lv,ysmall]) ((le_div_iff₀ (by positivity)).mpr (by
        nlinarith only [yden,lv,mul_le_mul_of_nonneg_left lcap y0]))
    have sign:4*(p.R/p.γ)≤b:=by simpa only [c,sqrt_sq (div_pos rp gp).le] using gate
    change S/z≤128*(1+(term p 2 k:ℝ))
    unfold term
    simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,Nat.cast_one,show ((2:ℝ)-1)=1 by norm_num,rpow_one,div_one,pow_one]
    simp only [show (2:ℝ)*2=4 by norm_num,show (4:ℝ)*2^2=16 by norm_num]
    rw [ite_eq_left]
    · change S/z≤128*(1+((max 1 ⌊min (V/2) (log V/(2*1*log (1/a)))⌋₊-1:ℕ):ℝ))
      rw [mul_one]
      let r:=⌊min (V/2) (log V/(2*log (1/a)))⌋₊
      have f:=Nat.lt_floor_add_one (min (V/2) (log V/(2*log (1/a))))
      have out:(r:ℝ)≤((max 1 r-1:ℕ):ℝ)+1:=by exact_mod_cast (show r≤(max 1 r-1)+1 by omega)
      change _<(r:ℝ)+1 at f
      change S/z≤128*(1+((max 1 r-1:ℕ):ℝ))
      rw [show S/z=32*y by dsimp only [y];ring]
      linarith only [out,f,m,Nat.cast_nonneg (α:=ℝ) (max 1 r-1)]
    · exact ⟨sign,show s<1 by change 0<1-s at pos;linarith only [pos]⟩
  · have sm:S/z≤64:=(div_le_iff₀ zp).mpr (le_of_not_ge late)
    linarith only [sm,Nat.cast_nonneg (α:=ℝ) (term p 2 k)]

end LongTails.Proofs.SeparableLogisticFiniteFace
