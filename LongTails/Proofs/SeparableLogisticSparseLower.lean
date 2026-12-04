import LongTails.Proofs.SeparableLogisticRepeatedDepth
import LongTails.Proofs.SeparableLogisticRepeatedBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs

namespace LogisticUniformSparseLower

lemma cap {k c g a s : ℝ} (hk : 4≤k) (ha : 0<a) (hs : s=1-a) (has : a≤1/10)
    (hc : 2+(k+2)^2/(k^2-2)+4*a≤c) (hcg : c*g^2=1) :
    g^2*(2*k^2+s*k^2+4*k*s) ≤ s*(k^2-2*s) := by
  have sp : 0<s := by linarith
  have small : s≤1 := by linarith
  have kp : 0<k^2-2 := by nlinarith [sq_nonneg (k-4)]
  have kp' : 0<k^2-2*s := by linarith
  have h1 : 2/s≤2+4*a := (div_le_iff₀ sp).mpr (by nlinarith [mul_nonneg ha.le (show 0≤1/2-a by linarith)])
  have h2 := div_le_div_of_nonneg_left (sq_nonneg (k+2)) kp (show k^2-2≤k^2-2*s by linarith)
  have hh : 2/s+(k+2)^2/(k^2-2*s)≤c := by linarith
  field_simp [sp.ne',kp'.ne'] at hh
  have mult := mul_le_mul_of_nonneg_right hh (sq_nonneg g)
  nlinarith only [mult,congrArg (fun z:ℝ=>s*(k^2-2*s)*z) hcg]

lemma scale {n ε c a : ℝ} (hn : 0<n) (hε : 0<ε) (ha : 0<a) (has : a≤1/10)
    (hcu : c≤10) (m : ℕ) (hm : 0<m)
    (hm' : (m:ℝ)≤Real.log (1/(2*n*ε))/(10000*Real.log (1/a))) :
    let Q := (1/(2*n*ε))^(1/100:ℝ)
    let V := Q/(1024*max 2 (max (c/2) (1/a)))
    (m:ℝ)+1≤min (V/2) (Real.log V/(2*Real.log (1/a))) := by
  let Q := (1/(2*n*ε))^(1/100:ℝ)
  let V := Q/(1024*max 2 (max (c/2) (1/a)))
  let L := Real.log (1/(2*n*ε))
  let z := Real.log (1/a)
  change (m:ℝ)+1≤min (V/2) (Real.log V/(2*z))
  have hUa : 10≤1/a := (le_div_iff₀ ha).mpr (by linarith)
  have hU : max (2:ℝ) (max (c/2) (1/a))=1/a := by
    rw [max_eq_right (by linarith : c/2≤1/a),max_eq_right (by linarith)]
  have hp : 0<1/(2*n*ε) := by positivity
  have hQ : 0<Q := Real.rpow_pos_of_pos hp _
  have hV : 0<V := by dsimp only [V];rw [hU];positivity
  have lQ : Real.log Q=L/100 := by dsimp [Q,L];rw [Real.log_rpow hp];ring
  have z₁ : 1≤z := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith only [Real.exp_one_lt_d9,hUa]
  have bound10 : Real.log 1024≤10 := by
    rw [show (1024:ℝ)=(2:ℝ)^10 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
  have lv : Real.log V=L/100-Real.log 1024-z := by
    dsimp only [V]
    rw [hU,Real.log_div hQ.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),lQ]
    dsimp only [z];ring
  change (m:ℝ)≤L/(10000*z) at hm'
  have mz := (le_div_iff₀ (by positivity)).mp hm'
  have mp : 1≤(m:ℝ) := by exact_mod_cast hm
  have zw : 10000*z≤L := by nlinarith only [mz,mul_le_mul_of_nonneg_right mp (show 0≤10000*z by positivity)]
  have fin : ((m:ℝ)+1)*(2*z)≤Real.log V := by linarith only [mz,lv,zw,z₁,bound10]
  refine le_min ?_ ((le_div_iff₀ (by positivity)).mpr fin)
  have incr := Real.log_le_sub_one_of_pos hV
  nlinarith only [fin,incr,mul_le_mul_of_nonneg_left z₁ (show 0≤(m:ℝ)+1 by positivity)]

open LongTails.Proofs.SeparableLogisticExecution

lemma hard_of_angle {p : Params} (P : Instance p) {k : ℕ} (hk : 4≤k) (hn : 2+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    {c a : ℝ} (hc : c=(p.R/p.γ)^2) (hcu : c≤10) (ha : 0<a) (au : a≤1/10)
    (hangle : 2+((k:ℝ)+2)^2/((k:ℝ)^2-2)+4*a≤c)
    (η : ℝ) (hη : 0<η) :
    let m:=⌊Real.log (1/(2*(p.n:ℝ)*p.ε))/(10000*Real.log (1/a))⌋₊
    ∃ I : Instance p, ∀ j≤m, p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let m:=⌊Real.log (1/(2*(p.n:ℝ)*p.ε))/(10000*Real.log (1/a))⌋₊
  change ∃ I : Instance p, ∀ j≤m, _
  by_cases hm : m=0
  · refine ⟨P,fun j hj=>?_⟩
    simpa only [show j=0 by omega,Function.iterate_zero_apply,loss_zero] using he
  have mp : 0<m:=Nat.pos_of_ne_zero hm
  let g:=p.γ/p.R
  have gp : 0<g := by dsimp [g];positivity
  have cg : c*g^2=1 := by rw [hc];dsimp [g];field_simp
  have k₁ : 4≤(k:ℝ) := by exact_mod_cast hk
  have kp : 0<(k:ℝ)^2-2 := by nlinarith [sq_nonneg ((k:ℝ)-4)]
  have ratio : 1≤((k:ℝ)+2)^2/((k:ℝ)^2-2) := (le_div_iff₀ kp).mpr (by nlinarith)
  have ca : 3≤c := by linarith
  have cap' := cap k₁ ha (s:=1-a) rfl au hangle cg
  have hgp : 3*g^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_right ca (sq_nonneg g),cg]
  have gap : 0<(1-a)-2*g^2 := by linarith
  have fm : (m:ℝ)≤Real.log (1/(2*(p.n:ℝ)*p.ε))/(10000*Real.log (1/a)) :=
    Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp mp))
  obtain ⟨qp,acc⟩:=SeparableLogisticRepeatTuning.normalized (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε
  have step':=scale (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε ha au hcu m mp fm
  let B:=η*p.R^2/(p.n:ℝ)
  have bp : 0<B := by dsimp [B];positivity
  have hs : B*(p.n:ℝ)/p.R^2=η := by dsimp [B];field_simp
  have hd : 1≤((k+1:ℕ):ℝ)*(1-2*g^2) := by
    push_cast
    nlinarith only [mul_nonneg (show 0≤(k:ℝ)-2 by linarith) (show 0≤1-2*g^2 by linarith),hgp]
  obtain ⟨I,hI⟩ := SeparableLogisticRepeatedDepth.hard (r:=2) (k:=k) (by omega) hn (by norm_num)
    gp ha (by linarith) (by linarith : 0<1-a) (by norm_num)
    (by norm_num;linarith only [gap]) (by norm_num;exact cap') cg (by dsimp [g];field_simp)
    hR hε he m mp qp acc (by norm_num at step' ⊢;exact step') (d:=k+1) (by omega) (by omega) hd B bp
  exact ⟨I,by simpa only [hs,show 2-1=1 by rfl,pow_one] using hI⟩

lemma hard {p : Params} (P : Instance p) {k : ℕ} (hk : 4≤k) (hn : 2+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    {c a : ℝ} (hc : c=(p.R/p.γ)^2) (hcu : c≤16/5) (ha : 0<a)
    (hangle : 2+((k:ℝ)+2)^2/((k:ℝ)^2-2)+4*a=c)
    (η : ℝ) (hη : 0<η) :
    let m:=⌊Real.log (1/(2*(p.n:ℝ)*p.ε))/(10000*Real.log (1/a))⌋₊
    ∃ I : Instance p, ∀ j≤m, p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have kr : 4≤(k:ℝ) := by exact_mod_cast hk
  have kp : 0<(k:ℝ)^2-2 := by nlinarith only [sq_nonneg ((k:ℝ)-4),kr]
  have ratio : 1≤((k:ℝ)+2)^2/((k:ℝ)^2-2) := (le_div_iff₀ kp).mpr (by nlinarith only [kr])
  exact hard_of_angle P hk hn hR hγ hε he hc (by linarith only [hcu]) ha (by linarith only [hcu,ratio,hangle]) hangle.le η hη

end LogisticUniformSparseLower
