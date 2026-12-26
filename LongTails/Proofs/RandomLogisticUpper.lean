import LongTails.Proofs.RandomLogisticShadow
import LongTails.Proofs.LogisticTargetSpan
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Setups.RandomStartLogistic LongTails.Algorithms.RandomStartLogistic
open LongTails.Setups LongTails.Algorithms
open MeasureTheory OracleTemplate

namespace LongTails.Proofs.RandomLogistic

variable {p : Params}

lemma coarse (I : Instance p) (hp : spec.valid p) (room : 1/Real.sqrt p.ε ≤ (p.n : ℝ)) :
    let T := ⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊
    (positive (LogisticTargetLoss.lowStep p.toParams), (0 : Point p)) ∉ failure I.val T := by
  intro T
  obtain ⟨valid, _, _, _⟩ := hp
  have ⟨_, _, _, _, gp, gr⟩ := valid
  obtain ⟨D, eq⟩ := LogisticTargetSpan.represent (p:=p.toParams) I.val I.property.1
    I.property.2 gp (gp.trans_le gr)
  obtain ⟨hr, h⟩ := LogisticTargetLoss.low_hit _ valid room D
  let η := LogisticTargetLoss.lowStep p.toParams
  have exists_hit (k : ℕ) (w : SeparableLogisticLossGD.Point p.toParams)
      (h : SeparableLogisticLossGD.loss D.val
        ((SeparableLogisticExecution.stoppedStep D.val η)^[k] w) ≤ p.ε) :
      ∃ j ≤ k, SeparableLogisticLossGD.loss D.val
        ((SeparableLogisticExecution.step D.val η)^[j] w) ≤ p.ε := by
    induction k generalizing w with
    | zero => exact ⟨0, le_rfl, h⟩
    | succ k ih =>
      by_cases hw : SeparableLogisticLossGD.loss D.val w ≤ p.ε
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

lemma upper (I : Instance p) (hp : spec.valid p) :
    let T := ⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊
    (law p T : Measure _) (failure I.val T) < ENNReal.ofReal p.δ := by
  intro T
  have ⟨⟨_, _, ep, _, gp, gr⟩, _, dp, _⟩ := hp
  by_cases room : 1/Real.sqrt p.ε ≤ (p.n:ℝ)
  · have h : (law p T : Measure _) = Measure.dirac
        (positive (LogisticTargetLoss.lowStep p.toParams), (0:Point p)) := by
      unfold law
      erw [ite_eq_left room]
      rfl
    rw [h, Measure.dirac_apply' _ (failure_measurable _ _),
        Set.indicator_of_notMem (coarse I hp room)]
    exact ENNReal.ofReal_pos.mpr dp
  · have h : law p T = gridLaw p T := by unfold law; exact ite_eq_right room
    rw [h]
    change Measure.map (draw p T) (PMF.uniformOfFintype (Grid p T)).toMeasure
      (failure I.val T) < _
    rw [Measure.map_apply (measurable_of_finite _) (failure_measurable _ _)]
    refine lt_of_le_of_lt (measure_mono ?_) (grid_bound I gp (gp.trans_le gr) dp T)
    intro s h hs
    exact safe_hit I gp gr ep s hs (fine_time hp (lt_of_not_ge room)) h

end LongTails.Proofs.RandomLogistic
