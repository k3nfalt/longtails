import LongTails.Proofs.SeparableLogisticSparseLower

namespace LongTails.Proofs.SeparableLogisticFourthPolynomialLower

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma cap {k c g a : ℝ} (hk : 4≤k) (ap : 0<a) (au : a≤1/10)
    (enough : 3+(k+3)^2/(k^2-3)+16*a≤c) (scale : c*g^2=1) :
    let s:=1-2*a
    g^2*(3*k^2+s*k^2+6*k*s)≤s*(k^2-3*s) := by
  intro s
  have sp : 0<s := by dsimp only [s];linarith only [au]
  have su : s≤1 := by dsimp only [s];linarith only [ap]
  have den : 0<k^2-3 := by nlinarith only [sq_nonneg (k-4),hk]
  have den' : 0<k^2-3*s := by linarith only [den,su]
  have a1 : 3/s≤3+16*a := (div_le_iff₀ sp).mpr (by
    dsimp only [s];nlinarith only [mul_nonneg ap.le (show 0≤1/10-a by linarith only [au]),ap])
  have a2:=div_le_div_of_nonneg_left (sq_nonneg (k+3)) den (show k^2-3≤k^2-3*s by linarith only [su])
  have sum : 3/s+(k+3)^2/(k^2-3*s)≤c := by linarith only [enough,a1,a2]
  field_simp [sp.ne',den'.ne'] at sum
  nlinarith only [mul_le_mul_of_nonneg_right sum (sq_nonneg g),congrArg (fun v:ℝ=>s*(k^2-3*s)*v) scale]

lemma steps {n ε c a : ℝ} (np : 0<n) (ep : 0<ε) (ap : 0<a) (au : a≤1/10) (cu : c≤10)
    (m : ℕ) (mp : 0<m) (count : (m:ℝ)≤Real.log (1/(2*n*ε))/(20000*Real.log (1/a))) :
    let Q:=(1/(2*n*ε))^(1/100:ℝ)
    let V:=Q/(1024*max 3 (max (c/3) (1/a)))
    (m:ℝ)+1≤min (V^(1/2:ℝ)/2) (Real.log V/(4*Real.log (1/a))) := by
  intro Q V
  let z:=Real.log (1/a)
  let L:=Real.log (1/(2*n*ε))
  have hUa : 10≤1/a := (le_div_iff₀ ap).mpr (by linarith only [au])
  have U : max (3:ℝ) (max (c/3) (1/a))=1/a := by
    rw [max_eq_right (by linarith only [cu,hUa] : c/3≤1/a),max_eq_right (by linarith only [hUa])]
  have pos : 0<1/(2*n*ε) := by positivity
  have qp : 0<Q := Real.rpow_pos_of_pos pos _
  have vp : 0<V := by dsimp only [V];rw [U];positivity
  have z1 : 1≤z := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [Real.exp_one_lt_d9,hUa])
  have bound : Real.log 1024≤10 := by
    rw [show (1024:ℝ)=(2:ℝ)^10 by norm_num,Real.log_pow];norm_num
    linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
  have ql : Real.log Q=L/100 := by dsimp only [Q,L];rw [Real.log_rpow pos];ring
  have vl : Real.log V=L/100-Real.log 1024-z := by
    dsimp only [V];rw [U,Real.log_div qp.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),ql];ring
  change (m:ℝ)≤L/(20000*z) at count
  have work:=(le_div_iff₀ (by linarith only [z1])).mp count
  have m1 : (1:ℝ)≤m := by exact_mod_cast mp
  have paid : 20000*z≤L := by nlinarith only [work,mul_le_mul_of_nonneg_right m1 (by linarith only [z1] : 0≤20000*z)]
  have step : ((m:ℝ)+1)*(4*z)≤Real.log V := by linarith only [work,paid,z1,bound,vl]
  refine le_min ?_ ((le_div_iff₀ (by linarith only [z1] : 0<4*z)).mpr step)
  have hh:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos vp (1/2:ℝ))
  rw [Real.log_rpow vp] at hh
  nlinarith only [hh,step,mul_le_mul_of_nonneg_right z1 (show 0≤(m:ℝ)+1 by positivity)]

lemma hard {p : Params} (P : Instance p) {k : ℕ} (hk : 4≤k) (hn : 3+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    {c a : ℝ} (hc : c=(p.R/p.γ)^2) (hcu : c≤10) (ap : 0<a) (au : a≤1/10)
    (hangle : 3+((k:ℝ)+3)^2/((k:ℝ)^2-3)+16*a≤c) (η : ℝ) (hη : 0<η) :
    let m:=⌊Real.log (1/(2*(p.n:ℝ)*p.ε))/(20000*Real.log (1/a))⌋₊
    ∃ I : Instance p, ∀ j≤m^2, p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro m
  by_cases hm : m=0
  · refine ⟨P,fun j hj=>?_⟩
    rw [hm] at hj
    norm_num at hj
    simpa only [hj,Function.iterate_zero_apply,loss_zero] using he
  have mp : 0<m:=Nat.pos_of_ne_zero hm
  let g:=p.γ/p.R
  have gp : 0<g := by dsimp [g];positivity
  have cg : c*g^2=1 := by rw [hc];dsimp [g];field_simp
  have k1 : 4≤(k:ℝ) := by exact_mod_cast hk
  have kp : 0<(k:ℝ)^2-3 := by nlinarith only [sq_nonneg ((k:ℝ)-4),k1]
  have ratio : 1≤((k:ℝ)+3)^2/((k:ℝ)^2-3) := (le_div_iff₀ kp).mpr (by nlinarith only [k1])
  have c4 : 4≤c := by linarith only [ratio,ap,hangle]
  have cap':=cap k1 ap au hangle cg
  have g4 : 4*g^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_right c4 (sq_nonneg g),cg]
  have gap : 0<(1-2*a)-3*g^2 := by linarith only [g4,au]
  have fm : (m:ℝ)≤Real.log (1/(2*(p.n:ℝ)*p.ε))/(20000*Real.log (1/a)) :=
    Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp mp))
  obtain ⟨qp,acc⟩:=SeparableLogisticRepeatTuning.normalized (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε
  have step':=steps (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε ap au hcu m mp fm
  let B:=η*p.R^2/(p.n:ℝ)
  have bp : 0<B := by dsimp [B];positivity
  have scale : B*(p.n:ℝ)/p.R^2=η := by dsimp [B];field_simp
  have hd : 1≤((k+2:ℕ):ℝ)*(1-2*g^2) := by
    push_cast
    nlinarith only [mul_nonneg (show 0≤(k:ℝ)-2 by linarith only [k1]) (show 0≤1-2*g^2 by linarith only [g4]),g4]
  obtain ⟨I,hI⟩:=SeparableLogisticRepeatedDepth.hard (r:=3) (k:=k) (by omega) hn (by norm_num)
    gp ap (by linarith only [au]) (by linarith only [au] : 0<1-2*a) (by norm_num)
    (by norm_num;linarith only [gap]) (by norm_num at cap' ⊢;linarith only [cap']) cg (by dsimp [g];field_simp)
    hR hε he m mp qp acc (by norm_num at step' ⊢;exact step') (d:=k+2) (by omega) (by omega) hd B bp
  exact ⟨I,by simpa only [scale,show 3-1=2 by rfl] using hI⟩

end LongTails.Proofs.SeparableLogisticFourthPolynomialLower
