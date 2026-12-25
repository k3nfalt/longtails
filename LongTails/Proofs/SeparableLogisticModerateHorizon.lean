import LongTails.Proofs.SeparableLogisticBalancedRows

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticBalancedRows
open LongTails.Proofs.SeparableLogisticModerate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticShortStep

lemma hard {p : Params} (hn : 3 ≤ (p.n : ℕ)) {g B : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B)
    (hε : 0 < p.ε) (hnε : (p.n:ℝ)*p.ε ≤ 1/5) (T : ℕ)
    (hbudget : ((p.n:ℝ)*p.ε)*(T:ℝ)*(B*g^2) ≤ 1/4096) :
    ∃ I : Instance p, ∀ j ≤ T,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  classical
  let m := ((p.n:ℕ)-1)/2
  let r := (p.n:ℕ)-2*m
  have hm : 0 < m := by omega
  have hr : 0 < r := by omega
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have r2 : (r:ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
  let k := 2*(m:ℝ)/r
  have hk : 1 ≤ k := (le_div_iff₀ rp).mpr (by
    rw [one_mul]; exact_mod_cast (show r ≤ 2*m by omega))
  obtain ⟨t,ht,ht',hkt,hfirst⟩ := calibrate hg (mul_pos hB rp) hk
  let b := Real.sqrt (1-g^2-t^2)
  have t0 := hg.trans_le ht
  have hunit : g^2+t^2+b^2=1 := by
    have hs : 0 ≤ 1-g^2-t^2 := by
      nlinarith only [pow_le_pow_left₀ hg.le hg' 2,pow_le_pow_left₀ t0.le ht' 2]
    rw [show b^2=_ from Real.sq_sqrt hs]; ring
  let e : Fin 3 ↪ Fin p.n := Fin.castLEEmb hn
  let index : Groups m r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let D := balanced index e g t b
  let η := B*(p.n:ℝ)/p.R^2
  let w (j : ℕ) := (step D η)^[j] 0
  let X (j : ℕ) := ⟪w j,arm e g (-g) 0⟫
  let Y (j : ℕ) := ⟪w j,arm e g t b⟫
  have eq (j : ℕ) : ⟪w j,arm e g t b⟫ = ⟪w j,arm e g t (-b)⟫ := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      rw [show w (j+1) = step D η (w j) from Function.iterate_succ_apply' _ _ _]
      exact (scores index e (B := B) hR rp ih).1
  have angle : 3*(2*g^2-(g^2-t*g)) ≤ 2*k*((g^2+t^2)-(g^2-t*g)) := by
    linarith only [mul_le_mul_of_nonneg_right hkt (add_pos hg t0).le]
  have upper := growth (mul_pos hB rp) hk (by nlinarith only [ht,hg]) (by positivity)
    angle hfirst X Y (by simp [X,w]) (by simp [Y,w]) (by
      intro j
      unfold X Y
      rw [show w (j+1) = step D η (w j) from Function.iterate_succ_apply' _ _ _]
      exact (scores index e (B := B) hR rp (eq j)).2)
  have miss (j : ℕ) (hj : j ≤ T) : p.ε < loss D (w j) := by
    apply lt_of_lt_of_le _ (SeparableLogisticActiveData.row_loss D (w j) (index (.inr (.inr ⟨0,hr⟩))))
    rw [lt_div_iff₀ (by positivity),mul_comm,show signed D _ = arm e g (-g) 0 from
      signed_at index _ _ _ (.inr (.inr ⟨0,hr⟩))]
    change (p.n:ℝ)*p.ε < Real.sigmoid (-X j)
    rw [Real.sigmoid_def,neg_neg,← one_div,lt_div_iff₀ (by positivity)]
    have hj' : (j:ℝ) ≤ T := by exact_mod_cast hj
    have h : 1+Real.exp (X j) ≤ 2+8*(T:ℝ)*(B*g^2) := by
      have u := mul_le_mul hj' r2 rp.le (Nat.cast_nonneg T)
      linarith only [upper j,mul_le_mul_of_nonneg_right u (show 0 ≤ B*g^2 by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) (by linarith only [hbudget,hnε])
  have hp := exact_params index e hm hr hg ht hunit hR hγ
  refine ⟨⟨D,hp.1,hp.2⟩,fun j hj => ?_⟩
  change p.ε < loss D ((stoppedStep D η)^[j] 0)
  rw [stopped_of_miss D _ j (fun i hi => miss i (hi.le.trans hj))]
  exact miss j hj

lemma at_scale {p : Params} {g H η : ℝ} (hg : 0 < g) (hg' : g ≤ 1/8)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hH : 5 ≤ H) (hn : 3 ≤ (p.n : ℕ))
    (hnH : (p.n:ℝ) ≤ H) (hε : 0 < p.ε) (hscale : p.ε*H^2=1) (hstep : η*p.R^2 ≤ H) :
    ∃ I : Instance p, ∀ j ≤ ⌊H/(4096*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let T := ⌊H/(4096*g^2)⌋₊
  let B := η*p.R^2/(p.n:ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hB' : B*(p.n:ℝ)=η*p.R^2 := div_mul_cancel₀ _ (by positivity)
  have hp : 0 < H := by linarith
  have hT : (T:ℝ)*(4096*g^2) ≤ H := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hs : (p.n:ℝ)*p.ε ≤ 1/5 := by
    have h : 5*(p.n:ℝ) ≤ H*H := mul_le_mul hH hnH (by positivity) hp.le
    linarith only [mul_le_mul_of_nonneg_right h hε.le,hscale]
  obtain ⟨I,hI⟩ := hard hn hg hg' hR hγ hB hε hs T (by
    have h := mul_le_mul hT (hB'.le.trans hstep) (by positivity) hp.le
    linarith only [mul_le_mul_of_nonneg_right h hε.le,hscale])
  have heq : B*(p.n:ℝ)/p.R^2=η := by rw [hB']; field_simp
  exact ⟨I,by simpa only [heq] using hI⟩

end LongTails.Proofs.SeparableLogisticShortStep
