import LongTails.Proofs.EmpiricalLogisticPerturbation
import LongTails.Proofs.SeparableLogisticInitialAccuracy

open Filter Set Topology
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum excess)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

open SeparableLogisticExecution (step stoppedStep stopped_of_miss)

lemma optimum_nonneg {p : Params} (D : Data p) : 0 ≤ optimum D :=
  le_ciInf (fun w : Point p => show 0 ≤ loss D w from risk_nonneg (p := p) _)

lemma trajectory_continuous {p : Params} (η : ℝ) (t : ℕ) :
    Continuous (fun z : Rows p => loss (dataset z) ((step (dataset z) η)^[t] 0)) := by
  have hc (k : ℕ) : Continuous (fun z : Rows p => (step (dataset z) η)^[k] 0) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp only [Function.iterate_succ_apply', step, gradient, signed_dataset]
      fun_prop
  simp only [loss, signed_dataset]
  fun_prop (disch := first | positivity | intro x; positivity)

lemma local_failure {p : Params} (z : Rows p) (hR : 0 < ‖z‖) (hz : margin (dataset z) = 0)
    (hε : p.ε < optimum (dataset z) - envelope z) (η : ℝ) (T : ℕ)
    {U : Set (Rows p)} (hU : U ∈ 𝓝 z) :
    ∃ y ∈ U, radius (dataset y) = radius (dataset z) ∧ margin (dataset y) = 0 ∧
      ∀ t ≤ T, p.ε < excess (dataset y) ((stoppedStep (dataset y) η)^[t] 0) := by
  let b := (optimum (dataset z) - p.ε + envelope z) / 2
  have h₁ : envelope z < b := by dsimp [b]; linarith
  have h₂ : p.ε + b < optimum (dataset z) := by dsimp [b]; linarith
  let V : Set (Rows p) := {y | ∀ t : Fin (T + 1),
    p.ε + b < loss (dataset y) ((step (dataset y) η)^[t.val] 0)}
  have hV : V ∈ 𝓝 z := by
    apply eventually_all.mpr
    intro t
    exact (trajectory_continuous η t.val).continuousAt (Ioi_mem_nhds (h₂.trans_le
      (optimum_le _ _)))
  obtain ⟨y, ⟨hy, hv⟩, hRy, hmy, hby⟩ := envelope_approached z hR hz h₁ (inter_mem hU hV)
  refine ⟨y, hy, hRy, hmy, fun t ht => ?_⟩
  have raw (j : ℕ) (hj : j ≤ T) := hv (⟨j, by omega⟩ : Fin (T+1))
  have hn : 0 ≤ optimum (dataset y) := optimum_nonneg _
  rw [stopped_of_miss]
  · dsimp only [excess]
    linarith only [raw t ht, hby]
  · intro j hj
    linarith only [raw j (by omega), hn, hby]

lemma stable_comparison {p : Params} (D : Instance p) (hR : 0 < p.R) {η : ℝ}
    (hη : 0 < η) (hscale : η * p.R^2 ≤ 1/8) (v : Point p) (T : ℕ) :
    (T:ℝ) * (2*η) * (loss D.val ((step D.val η)^[T] 0) - loss D.val v) ≤ ‖v‖^2 := by
  let w (t : ℕ) := (step D.val η)^[t] 0
  have move (t : ℕ) (h : loss D.val (w t) ≤ Real.log 2) :
      loss D.val (w (t+1)) ≤ loss D.val (w t) - η/2 * ‖gradient D.val (w t)‖^2 := by
    have hs : η * p.R ^ 2 * loss D.val (w t) ≤ 1 / 8 := by
      apply (mul_le_mul_of_nonneg_right hscale (risk_nonneg (p := p) _)).trans
      change 1 / 8 * loss D.val (w t) ≤ _
      linarith only [h, Real.log_two_lt_d9]
    simpa only [w, Function.iterate_succ_apply'] using
      SeparableLogisticStableDescent.step_bound D hη hR hs
  have small (t : ℕ) : loss D.val (w t) ≤ Real.log 2 := by
    induction t with
    | zero => exact (loss_zero _).le
    | succ t ih =>
      linarith only [move t ih, ih, mul_nonneg (by positivity : 0 ≤ η/2)
        (sq_nonneg ‖gradient D.val (w t)‖)]
  have hd : Antitone (fun t => loss D.val (w t)) := by
    apply antitone_nat_of_succ_le
    intro t
    linarith only [move t (small t), mul_nonneg (by positivity : 0 ≤ η/2)
      (sq_nonneg ‖gradient D.val (w t)‖)]
  have htel (t : ℕ) (ht : t ≤ T) :
      ‖w t-v‖^2 + (t:ℝ)*(2*η)*(loss D.val (w T)-loss D.val v) ≤ ‖v‖^2 := by
    induction t with
    | zero => simp [w]
    | succ t ih =>
      have hc := SeparableLogisticInitialAccuracy.compare D.val (w t) v
      have hm := move t (small t)
      have hf := hd ht
      have hw : w (t+1) = w t - η • gradient D.val (w t) :=
        Function.iterate_succ_apply' (step D.val η) t 0
      rw [hw, sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη, mul_pow, Nat.cast_succ]
      nlinarith only [ih (by omega), mul_le_mul_of_nonneg_left hc hη.le,
        mul_le_mul_of_nonneg_left hm hη.le, mul_le_mul_of_nonneg_left hf hη.le]
  change (T:ℝ) * (2*η) * (loss D.val (w T) - loss D.val v) ≤ ‖v‖^2
  linarith only [htel T le_rfl, sq_nonneg ‖w T-v‖]

lemma iterate_below {p : Params} (D : Instance p) (hR : 0 < p.R) {b : ℝ}
    (hb : optimum D.val < b) :
    ∃ T, loss D.val ((step D.val (1 / (8 * p.R ^ 2)))^[T] 0) < b := by
  obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt (f := loss D.val) hb
  let η := 1 / (8 * p.R ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηR : η * p.R ^ 2 = 1 / 8 := by dsimp [η]; field_simp
  obtain ⟨T, ht⟩ := exists_nat_gt (‖v‖^2 / (2*η*(b-loss D.val v)))
  refine ⟨T, ?_⟩
  have hk := (div_lt_iff₀ (show 0 < 2*η*(b-loss D.val v) by positivity)).mp ht
  by_contra! hf
  have hm := stable_comparison D hR hη hηR.le v T
  change b ≤ loss D.val ((step D.val η)^[T] 0) at hf
  nlinarith only [hm, hk, mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (T:ℝ)*(2*η))]

lemma stopped_or_raw {p : Params} (D : Data p) (η : ℝ) (T : ℕ) :
    loss D ((stoppedStep D η)^[T] 0) ≤ p.ε ∨
      (stoppedStep D η)^[T] 0 = (step D η)^[T] 0 := by
  by_cases H : ∃ t ≤ T, loss D ((step D η)^[t] 0) ≤ p.ε
  · obtain ⟨t, ht, hh⟩ := H
    exact Or.inl (SeparableLogisticExecution.stopped_reaches _ _ ht hh)
  · exact Or.inr (stopped_of_miss _ _ _ fun j hj =>
      lt_of_not_ge fun h => H ⟨j, hj.le, h⟩)

lemma local_success {p : Params} (z : Rows p) (hR : 0 < p.R)
    (had : radius (dataset z) = p.R) (hm : margin (dataset z) = p.γ)
    (hε : optimum (dataset z) - envelope z < p.ε) :
    ∃ T : ℕ, ∀ᶠ y in 𝓝 z, margin (dataset y) = 0 →
      excess (dataset y) ((stoppedStep (dataset y) (1 / (8*p.R^2)))^[T] 0) ≤ p.ε := by
  let b := (optimum (dataset z) - p.ε + envelope z) / 2
  have hb : b < envelope z := by dsimp [b]; linarith
  have he : optimum (dataset z) < p.ε + b := by dsimp [b]; linarith
  obtain ⟨T, hT⟩ := iterate_below (⟨dataset z, hm, had⟩ : Instance p) hR he
  refine ⟨T, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 z, loss (dataset y)
      ((step (dataset y) (1/(8*p.R^2)))^[T] 0) < p.ε+b :=
    (trajectory_continuous _ _).continuousAt (Iio_mem_nhds hT)
  filter_upwards [hnear, below_envelope_near z hb] with y hy hlow hmy
  rcases stopped_or_raw (dataset y) (1/(8*p.R^2)) T with hit | eq
  · dsimp only [excess]
    linarith only [hit, optimum_nonneg (dataset y)]
  · rw [eq]
    dsimp only [excess]
    linarith only [hy, hlow hmy]

end LongTails.Proofs.EmpiricalLogisticExcess
