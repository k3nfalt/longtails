import LongTails.Proofs.SeparableLogisticSparseLower

namespace LongTails.Proofs.SeparableLogisticGrowingLower

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma cap {r k c g a : ℝ} (hr : 2≤r) (hk : 0<k) (den : 0<k^2-r) (ap : 0<a) (au : 2*r*a≤1)
    (enough : r+(k+r)^2/(k^2-r)+2*r^2*a≤c) (scale : c*g^2=1) :
    let s:=1-(r-1)*a
    0<s ∧ 0<s-r*g^2 ∧ g^2*(r*k^2+s*k^2+2*r*k*s)≤s*(k^2-r*s) := by
  intro s
  have rp : 0<r := by linarith only [hr]
  have sl : 1/2≤s := by dsimp only [s];nlinarith only [au,ap]
  have su : s≤1 := by dsimp only [s];nlinarith only [mul_le_mul_of_nonneg_right hr ap.le,ap]
  have sp : 0<s := by linarith only [sl]
  have den' : 0<k^2-r*s := by nlinarith only [den,mul_le_mul_of_nonneg_left su rp.le]
  have first : r/s≤r+2*r^2*a := (div_le_iff₀ sp).mpr (by
    have room:=mul_le_mul_of_nonneg_left sl (show 0≤2*r^2*a by positivity)
    dsimp only [s] at room ⊢
    nlinarith only [room,mul_nonneg rp.le ap.le])
  have second : (k+r)^2/(k^2-r*s)≤(k+r)^2/(k^2-r) :=
    div_le_div_of_nonneg_left (sq_nonneg _) den (by nlinarith only [mul_le_mul_of_nonneg_left su rp.le])
  have key : r/s+(k+r)^2/(k^2-r*s)≤c := by linarith only [first,second,enough]
  have strict : r/s<c := lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (sq_pos_of_pos (add_pos hk rp)) den')) key
  have gs : 0<g^2 := lt_of_le_of_ne (sq_nonneg _) (by rintro h;rw [←h,mul_zero] at scale;norm_num at scale)
  have gap:=mul_lt_mul_of_pos_right ((div_lt_iff₀ sp).mp strict) gs
  have hard:=key
  field_simp [sp.ne',den'.ne'] at hard
  refine ⟨sp,by nlinarith only [gap,congrArg (fun z:ℝ=>s*z) scale],?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hard gs.le,congrArg (fun z:ℝ=>s*(k^2-r*s)*z) scale]

lemma steps {n ε c r a d : ℝ} (np : 0<n) (ep : 0<ε) (hr : 2≤r) (dp : 0<d) (dr : d≤r)
    (ap : 0<a) (au : 2*r*a≤1) (cu : c≤2*r) (m : ℕ) (mp : 0<m)
    (count : (m:ℝ)≤Real.log (1/(2*n*ε))/(4000*r*Real.log (1/a))) :
    let Q:=(1/(2*n*ε))^(1/100:ℝ)
    let V:=Q/(1024*max r (max (c/r) (1/a)))
    (m:ℝ)+1≤min (V^(1/d)/2) (Real.log V/(2*d*Real.log (1/a))) := by
  intro Q V
  let z:=Real.log (1/a)
  let L:=Real.log (1/(2*n*ε))
  have rp : 0<r := by linarith only [hr]
  have ma : 2*r≤1/a := (le_div_iff₀ ap).mpr au
  have U : max r (max (c/r) (1/a))=1/a := by
    rw [max_eq_right ((div_le_iff₀ rp).mpr (by nlinarith only [cu,mul_le_mul_of_nonneg_right (show 2≤1/a by linarith only [ma,hr]) rp.le])),
      max_eq_right (by linarith only [ma,rp])]
  have pos : 0<1/(2*n*ε) := by positivity
  have qp : 0<Q:=Real.rpow_pos_of_pos pos _
  have vp : 0<V := by dsimp only [V];rw [U];positivity
  have z1 : 1≤z := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [Real.exp_one_lt_d9,ma,hr])
  have zp : 0<z := by linarith only [z1]
  have bound : Real.log 1024≤10 := by
    rw [show (1024:ℝ)=(2:ℝ)^10 by norm_num,Real.log_pow];norm_num
    linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
  have ql : Real.log Q=L/100 := by dsimp only [Q,L];rw [Real.log_rpow pos];ring
  have vl : Real.log V=L/100-Real.log 1024-z := by
    dsimp only [V];rw [U,Real.log_div qp.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),ql];ring
  change (m:ℝ)≤L/(4000*r*z) at count
  have work:=(le_div_iff₀ (by positivity)).mp count
  have m1 : 1≤(m:ℝ) := by exact_mod_cast mp
  have rz : 2*z≤r*z := mul_le_mul_of_nonneg_right hr zp.le
  have below :=mul_le_mul_of_nonneg_right m1 (mul_nonneg rp.le zp.le)
  have scaled:=mul_le_mul_of_nonneg_right dr (show 0≤((m:ℝ)+1)*z by positivity)
  have step : ((m:ℝ)+1)*(2*d*z)≤Real.log V := by nlinarith only [work,scaled,rz,below,z1,bound,vl]
  refine le_min ?_ ((le_div_iff₀ (by positivity)).mpr step)
  have hh:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos vp (1/d:ℝ))
  rw [Real.log_rpow vp,one_div,←div_eq_inv_mul] at hh
  have hi:=(div_le_iff₀ dp).mp hh
  apply (mul_le_mul_iff_right₀ dp).mp
  rw [one_div]
  nlinarith only [hi,step,mul_le_mul_of_nonneg_right z1 (show 0≤d*((m:ℝ)+1) by positivity),dp]

lemma hard {p : Params} (P : Instance p) {r k : ℕ} (rk : 2≤r) (hk : 0<k) (hn : r+k=(p.n:ℕ))
    (den : 0<(k:ℝ)^2-r) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    {c a : ℝ} (hc : c=(p.R/p.γ)^2) (cu : c≤2*r) (ap : 0<a) (au : 2*r*a≤1)
    (enough : r+((k:ℝ)+r)^2/((k:ℝ)^2-r)+2*(r:ℝ)^2*a≤c) (η : ℝ) (hη : 0<η)
    (negative : 1≤((p.n:ℝ)-1)*(1-2*(p.γ/p.R)^2)) :
    let m:=⌊Real.log (1/(2*(p.n:ℝ)*p.ε))/(4000*r*Real.log (1/a))⌋₊
    ∃ I : Instance p,∀ j≤m^(r-1),p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro m
  by_cases mz : m=0
  · refine ⟨P,fun j hj=>?_⟩
    rw [mz,zero_pow (by omega : r-1≠0)] at hj
    simpa only [show j=0 by omega,Function.iterate_zero_apply,loss_zero] using he
  have mp:=Nat.pos_of_ne_zero mz
  have rp : (2:ℝ)≤r := by exact_mod_cast rk
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  let g:=p.γ/p.R
  have gp : 0<g:=div_pos hγ hR
  have cg : c*g^2=1 := by rw [hc];dsimp only [g];field_simp
  obtain ⟨sp,gap,geometry⟩:=cap rp kp den ap au enough cg
  have fm : (m:ℝ)≤Real.log (1/(2*(p.n:ℝ)*p.ε))/(4000*r*Real.log (1/a)) :=
    Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp mp))
  have npos : (0:ℝ)<p.n := by exact_mod_cast p.n.pos
  obtain ⟨qp,acc⟩:=SeparableLogisticRepeatTuning.normalized npos hε
  have da : 0<((r-1:ℕ):ℝ) := by exact_mod_cast (show 0<r-1 by omega)
  have dr : ((r-1:ℕ):ℝ)≤r := by exact_mod_cast Nat.sub_le r 1
  have room:=steps npos hε rp da dr ap au cu m mp fm
  let B:=η*p.R^2/(p.n:ℝ)
  have bp : 0<B := by dsimp only [B];positivity
  have eq : B*(p.n:ℝ)/p.R^2=η := by dsimp only [B];field_simp
  let d:=(p.n:ℕ)-1
  have n2 : 2≤d := by dsimp only [d];omega
  have ne : d+1=(p.n:ℕ) := by dsimp only [d];omega
  have neg : 1≤(d:ℝ)*(1-2*g^2) := by
    change 1≤((p.n:ℕ)-1:ℕ)*(1-2*g^2)
    rw [Nat.cast_sub (by omega : 1≤(p.n:ℕ)),Nat.cast_one]
    exact negative
  obtain ⟨I,miss⟩:=SeparableLogisticRepeatedDepth.hard hk hn rk gp ap
    (by nlinarith only [au,mul_le_mul_of_nonneg_right rp ap.le]) sp rfl gap geometry cg (by dsimp only [g];field_simp)
    hR hε he m mp qp acc room n2 ne neg B bp
  exact ⟨I,by simpa only [eq] using miss⟩

end LongTails.Proofs.SeparableLogisticGrowingLower
