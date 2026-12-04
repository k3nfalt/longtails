import LongTails.Proofs.SeparableLogisticSparseLower
import LongTails.Proofs.SeparableLogisticCriticalLower

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs LongTails.Proofs.SeparableLogisticExecution

namespace LogisticUniformSparseJointLower

lemma linear {p : Params} {k : ℕ} (hk : 4≤k) (hn : 2+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (he : p.ε<Real.log 2) (acc : (p.n:ℝ)*p.ε<Real.log 2)
    (hc : 3≤(p.R/p.γ)^2) (η : ℝ) (hη : 0<η) (t : ℕ) (ht : (t:ℝ)≤(p.n:ℝ)/12) :
    ∃ I : Instance p, ∀ j≤t, p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have gp : 0<g := by dsimp [g];positivity
  have bp : 0<B := by dsimp [B];positivity
  have hs : B*(p.n:ℝ)/p.R^2=η := by dsimp [B];field_simp
  have id₀ : (p.R/p.γ)^2*g^2=1 := by dsimp [g];field_simp
  have g₃ : 3*g^2≤1 := by nlinarith only [id₀,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have kk : (2:ℝ)+k=(p.n:ℝ) := by exact_mod_cast hn
  obtain ⟨I,hI⟩:=SeparableLogisticCriticalLower.rare_delay (k:=k+1) (by omega) (by omega)
    gp (by linarith [sq_nonneg g]) hR (by dsimp [g];field_simp) bp he acc t (by
      push_cast
      have kh : 0≤(k:ℝ) := by positivity
      nlinarith only [ht,kk,g₃,mul_le_mul_of_nonneg_left g₃ kh])
  exact ⟨I,by simpa [hs] using hI⟩

lemma hard_of_angle {p : Params} (P : Instance p) {k : ℕ} (hk : 4≤k) (hn : 2+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) {c a : ℝ} (hc : c=(p.R/p.γ)^2)
    (hcu : c≤10) (ha : 0<a) (au : a≤1/10) (hangle : 2+((k:ℝ)+2)^2/((k:ℝ)^2-2)+4*a≤c)
    (η : ℝ) (hη : 0<η) :
    let m:=⌊((p.n:ℝ)+Real.log (2/p.ε)/Real.log (1/a))/65536⌋₊
    ∃ I : Instance p, ∀ j≤m, p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let n:ℝ:=p.n
  let z:=Real.log (1/a)
  let L:=Real.log (1/(2*n*p.ε))
  let m:=⌊(n+Real.log (2/p.ε)/z)/65536⌋₊
  change ∃ I : Instance p, ∀ j≤m, _
  have k₁ : 4≤(k:ℝ) := by exact_mod_cast hk
  have kp : 0<(k:ℝ)^2-2 := by nlinarith [sq_nonneg ((k:ℝ)-4)]
  have ratio : 1≤((k:ℝ)+2)^2/((k:ℝ)^2-2) := (le_div_iff₀ kp).mpr (by nlinarith)
  have ca : 3≤c := by linarith
  have z₁ : 1≤z := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hUa : 10≤1/a := (le_div_iff₀ ha).mpr (by linarith)
    linarith only [Real.exp_one_lt_d9,hUa]
  have np : 0<n := by dsimp [n];positivity
  have zp : 0<z := by linarith
  by_cases small : (m:ℝ)≤n/12
  · exact linear hk hn hR hγ he acc (hc ▸ ca) η hη m small
  have mp : 0<m := by
    by_contra! hz
    have hm : m=0 := by omega
    rw [hm] at small
    push_cast at small
    linarith
  have ml : (m:ℝ)≤(n+Real.log (2/p.ε)/z)/65536 := Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp mp))
  have logid : Real.log (2/p.ε)=L+Real.log (4*n) := by
    dsimp [L]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have le4 : Real.log (4*n)≤4*n := by linarith only [Real.log_le_sub_one_of_pos (show 0<4*n by positivity)]
  have zml := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num)).mp ml) zp.le
  rw [add_mul,div_mul_cancel₀ _ zp.ne',logid] at zml
  have nh := mul_lt_mul_of_pos_right (show n<12*(m:ℝ) by linarith) zp
  have base : (m:ℝ)≤L/(10000*z) := (le_div_iff₀ (by positivity)).mpr (by
    nlinarith only [zml,nh,le4,mul_le_mul_of_nonneg_left z₁ np.le,mul_nonneg zp.le (show 0≤(m:ℝ) by positivity)])
  obtain ⟨I,hI⟩:=LogisticUniformSparseLower.hard_of_angle P hk hn hR hγ hε he hc hcu ha au hangle η hη
  exact ⟨I,fun j hj=>hI j (hj.trans (Nat.le_floor base))⟩

lemma hard {p : Params} (P : Instance p) {k : ℕ} (hk : 4≤k) (hn : 2+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) {c a : ℝ} (hc : c=(p.R/p.γ)^2)
    (hcu : c≤16/5) (ha : 0<a) (hangle : 2+((k:ℝ)+2)^2/((k:ℝ)^2-2)+4*a=c)
    (η : ℝ) (hη : 0<η) :
    let m:=⌊((p.n:ℝ)+Real.log (2/p.ε)/Real.log (1/a))/65536⌋₊
    ∃ I : Instance p, ∀ j≤m, p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have kr : 4≤(k:ℝ) := by exact_mod_cast hk
  have kp : 0<(k:ℝ)^2-2 := by nlinarith only [sq_nonneg ((k:ℝ)-4),kr]
  have ratio : 1≤((k:ℝ)+2)^2/((k:ℝ)^2-2) := (le_div_iff₀ kp).mpr (by nlinarith only [kr])
  exact hard_of_angle P hk hn hR hγ hε he acc hc (by linarith only [hcu]) ha
    (by linarith only [hcu,ratio,hangle]) hangle.le η hη

end LogisticUniformSparseJointLower
