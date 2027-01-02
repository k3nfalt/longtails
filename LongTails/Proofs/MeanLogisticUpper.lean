import LongTails.Proofs.MeanLogisticRisk
import LongTails.Proofs.LogisticTargetSpan
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open LongTails.Setups LongTails.Algorithms
open MeasureTheory OracleTemplate

namespace LongTails.Proofs.MeanLogistic

variable {p : Params}

lemma coarse (I : Instance p) (hp : spec.valid p) (room : 1/Real.sqrt p.ε ≤ (p.n : ℝ)) :
    let T := ⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊
    (positive (LogisticTargetLoss.lowStep (zeroStartParams p)), (0 : Point p)) ∉ failure I.val T := by
  intro T
  have valid : SeparableLogisticSquare.spec.valid (zeroStartParams p) := hp.1
  have ⟨_, _, _, _, gp, gr⟩ := valid
  obtain ⟨D, eq⟩ := LogisticTargetSpan.represent (p:=(zeroStartParams p)) I.val I.property.1
    I.property.2 gp (gp.trans_le gr)
  obtain ⟨hr, h⟩ := LogisticTargetLoss.low_hit _ valid room D
  let η := LogisticTargetLoss.lowStep (zeroStartParams p)
  have exists_hit (k : ℕ) (w : SeparableLogisticSquare.Point (zeroStartParams p))
      (h : SeparableLogisticSquare.loss D.val
        ((SeparableLogisticExecution.stoppedStep D.val η)^[k] w) ≤ p.ε) :
      ∃ j ≤ k, SeparableLogisticSquare.loss D.val
        ((SeparableLogisticExecution.step D.val η)^[j] w) ≤ p.ε := by
    induction k generalizing w with
    | zero => exact ⟨0, le_rfl, h⟩
    | succ k ih =>
      by_cases hw : SeparableLogisticSquare.loss D.val w ≤ (zeroStartParams p).ε
      · exact ⟨0, Nat.zero_le _, hw⟩
      rw [Function.iterate_succ_apply, SeparableLogisticExecution.stoppedStep, ite_eq_right hw] at h
      obtain ⟨j,hj,hv⟩ := ih _ h
      exact ⟨j+1, by omega, by rwa [Function.iterate_succ_apply]⟩
  change (0 : Point p) ∉ miss I.val (positive η).val T
  rw [positive, dite_eq_left hr, hit_iff]
  obtain ⟨j,hj,hv⟩ := exists_hit T 0 h
  rw [eq] at hv
  exact ⟨j,hj,hv⟩

lemma fine_time (hp : spec.valid p) (fine : (p.n:ℝ) < 1/Real.sqrt p.ε) :
    32*(p.R/p.γ)^2*(p.n:ℝ) ≤
      (⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊ : ℝ) := by
  obtain ⟨⟨n5, _, ep, _, _, _⟩, _⟩ := hp
  have hn : 5 ≤ (p.n:ℝ) := by exact_mod_cast n5
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt p.ε)).mp fine
  have hs : 5 * Real.sqrt p.ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)).trans h.le
  have he : p.ε ≤ 1/25 := by
    nlinarith [Real.sq_sqrt ep.le, Real.sqrt_nonneg p.ε]
  have ht : (p.n:ℝ) ≤ Real.log (2/p.ε)/p.ε := by
    apply fine.le.trans
    rw [div_le_div_iff₀ (by positivity) ep]
    have hl : 1 ≤ Real.log (2/p.ε) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (Real.exp_one_lt_three.le.trans ((le_div_iff₀ ep).mpr (by linarith)))
    nlinarith [Real.sq_sqrt ep.le, Real.sqrt_nonneg p.ε,
      mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg p.ε)]
  rw [min_eq_left ht]
  apply le_trans _ (Nat.le_ceil _)
  have hd : 32 ≤ 2^17*(Real.log 2-p.ε) := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (p.R/p.γ)^2*(p.n:ℝ) by positivity)]

lemma upper (I : Instance p) (hp : spec.valid p) {δ : ℝ} (hδ : 0 < δ ∧ δ < 1/1024) :
    let T := ⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊
    meets δ I T (law p δ T : Measure (Seed p)) := by
  intro T
  by_cases room : 1/Real.sqrt p.ε ≤ (p.n:ℝ)
  · let s : Seed p := (positive (LogisticTargetLoss.lowStep (zeroStartParams p)),0)
    have h : (law p δ T : Measure (Seed p)) = Measure.dirac s := by
      unfold law
      erw [ite_eq_left room]
      rfl
    have e : s ∉ failure I.val T := coarse I hp room
    rw [h,meets,integral_dirac,Measure.dirac_apply' _ (failure_measurable _ _),
      Set.indicator_of_notMem e]
    exact ⟨⟨integrable_dirac (by finiteness),le_of_not_gt e⟩, ENNReal.ofReal_pos.mpr hδ.1⟩
  unfold law
  erw [ite_eq_right room]
  exact fine_risk hp hδ I (lt_of_not_ge room) (fine_time hp (lt_of_not_ge room)) (tuned hp δ T)

lemma joint_run {δ : ℝ} (I : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p I O)
    (b : Fin 1 → ℕ) (h : meets δ I (b 0) (P : Measure (Seed p))) :
    let A := gd p P
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    let ν : ProbabilityMeasure _ := ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩
    spec.successful p I out ν ∧
      (ν : Measure _) {ω | p.ε < loss I.val (out ω)} < ENNReal.ofReal δ := by
  exact ⟨(risk_run I P O hO b).mpr h.1, (failure_run δ I P O hO b).mpr h.2⟩

end LongTails.Proofs.MeanLogistic
