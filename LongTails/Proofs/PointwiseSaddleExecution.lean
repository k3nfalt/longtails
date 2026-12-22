import LongTails.Proofs.PointwiseSaddleBudget
import LongTails.Proofs.Execution

namespace LongTails.Proofs.PointwiseSaddleExecution

open LongTails.Setups.PointwiseSaddle LongTails.Algorithms.PointwiseSaddle
open PointwiseSaddleEscape PointwiseSaddleBudget LongTails.Algorithms
open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

variable {p : Params}

noncomputable def move (p : Params) (f : Point p → ℝ) (x : Point p) : Point p :=
  step p x (gradient f x) (fderiv ℝ (gradient f) x)

def certified (p : Params) (f : Point p → ℝ) (x : Point p) : Prop :=
  ‖gradient f x‖ ≤ tolerance p ∧ ¬ ∃ s, escape p (gradient f x) (fderiv ℝ (gradient f) x) s

noncomputable def credit (p : Params) (f : Point p → ℝ) (x : Point p) : ℝ :=
  if ‖gradient f x‖ ≤ tolerance p then drop p else 0

section
open LongTails.Setups.PointwiseHessianStationarity (broadSpec)
open LongTails.Algorithms.PointwiseHessianModelFlow (energy stopTime displacement energyCap)

private lemma flow_aux {q : LongTails.Setups.PointwiseHessianStationarity.Params}
    (hv : broadSpec.valid q) {f : LongTails.Setups.PointwiseHessianStationarity.Point q → ℝ}
    (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ q.L₀ + q.L₁ * ‖gradient f x‖)
    (x : LongTails.Setups.PointwiseHessianStationarity.Point q) (hg : q.ε < ‖gradient f x‖) :
    let g := gradient f x
    let H := fderiv ℝ (gradient f) x
    let t := stopTime q g H
    let y := x + displacement g H t
    f y ≤ f x ∧ (‖gradient f y‖ ≤ q.ε ∨ f y + 3 / 4 * energyCap q ≤ f x) := by
  intro g H t y
  obtain ⟨herr, hdec⟩ := HessianModelFlowDescent.stopped_estimates hv hf hT x hg
  obtain ⟨ht, _, hstop⟩ := HessianModelFlowPath.stop_spec g H hv hg
  have he : 0 ≤ energy g H t := by
    unfold energy
    exact intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) he)).trans hdec, ?_⟩
  rcases hstop with h | h
  · exact Or.inl ((norm_le_norm_sub_add _ _).trans ((add_le_add herr h).trans
      (show q.ε / 15 + q.ε / 2 ≤ q.ε by linarith only [hv.2.2.2.2.2])))
  · right
    rw [← h]
    exact hdec

end

lemma flow_progress (hp : positive p) {f : Point p → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖)
    (x : Point p) (hg : tolerance p < ‖gradient f x‖) :
    f (move p f x) ≤ f x ∧
      (‖gradient f (move p f x)‖ ≤ tolerance p ∨ f (move p f x) + drop p ≤ f x) := by
  simp only [move, step, not_le.mpr hg, ite_false]
  obtain ⟨hle, h | h⟩ := flow_aux (flow_valid hp) hf hT x hg
  · exact ⟨hle, Or.inl h⟩
  · exact ⟨hle, Or.inr ((add_le_add le_rfl (min_le_left _ _)).trans h)⟩

lemma progress (hp : positive p) {f : Point p → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖)
    (x : Point p) (hx : ¬ certified p f x) :
    drop p + credit p f x ≤ 2 * (f x - f (move p f x)) + credit p f (move p f x) := by
  have hd := drop_pos hp
  have hnon : 0 ≤ credit p f (move p f x) := by unfold credit; split <;> linarith
  by_cases hg : ‖gradient f x‖ ≤ tolerance p
  · have hs : ∃ s, escape p (gradient f x) (fderiv ℝ (gradient f) x) s := by
      by_contra h
      exact hx ⟨hg, h⟩
    have hdec : f (move p f x) + drop p ≤ f x := by
      simp only [move, step, hg, ite_true, hs, dite_true]
      exact (add_le_add le_rfl (min_le_right _ _)).trans
        (escape_decrease hp hf hT x _ hg hs.choose_spec)
    rw [credit, ite_eq_left hg]
    linarith
  · rw [credit, ite_eq_right hg]
    obtain ⟨hle, h | h⟩ := flow_progress hp hf hT x (lt_of_not_ge hg)
    · rw [credit, ite_eq_left h]
      linarith
    · linarith

lemma accuracy (hp : positive p) (f : Point p → ℝ) (O : Oracle (Point p) (Reply p))
    (hf : spec.admissible p f O) (k : ℕ) (hk : 2 * p.Δ + drop p < k * drop p) :
    certified p f ((move p f)^[k] 0) := by
  have hd := drop_pos hp
  have inv (j : ℕ) : let x := (move p f)^[j] 0
      certified p f x ∨ j * drop p ≤ 2 * (f 0 - f x) + credit p f x := by
    induction j with
    | zero =>
      right
      simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_self, mul_zero, zero_add]
      unfold credit
      split <;> linarith
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      let x := (move p f)^[j] 0
      by_cases hx : certified p f x
      · have heq : move p f x = x := by simp only [move, step, hx.1, ite_true, hx.2, dite_false]
        exact Or.inl (heq.symm ▸ hx : certified p f (move p f x))
      · right
        have h := ih.resolve_left hx
        have hprogress := progress hp hf.1 hf.2.1 x hx
        push_cast
        linarith
  refine (inv k).resolve_right ?_
  intro h
  have hc : credit p f ((move p f)^[k] 0) ≤ drop p := by unfold credit; split <;> linarith
  linarith [hf.2.2.1 ((move p f)^[k] 0)]

lemma success (hp : positive p) (f : Point p → ℝ) (O : Oracle (Point p) (Reply p))
    (hf : spec.admissible p f O) (k : ℕ) (hk : 2 * p.Δ + drop p < k * drop p) :
    spec.successful p f (fun ω : (algorithm p).Seed × ((i : ℕ) → O.Seed i) =>
      execute O (algorithm p) (fun _ => k) ω.1 ω.2)
      ⟨((algorithm p).law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  let x := (move p f)^[k] 0
  have hex (seed : (algorithm p).Seed) (ξ : (i : ℕ) → O.Seed i) :
      execute O (algorithm p) (fun _ => k) seed ξ = x := by
    let reply : Point p → Reply p := fun z => (f z, gradient f z, fderiv ℝ (gradient f) z)
    rw [execute_eq_of_answer_eq O reply
      (fun hist q u => hf.2.2.2 hist u q), execute_iterate]
    rfl
  have hx : certified p f x := accuracy hp f O hf k hk
  have hg : ‖gradient f x‖ ≤ p.ε := hx.1.trans (min_le_left _ _)
  let P : ProbabilityMeasure ((algorithm p).Seed × ((i : ℕ) → O.Seed i)) :=
    ⟨((algorithm p).law : Measure _).prod (O.law : Measure _), inferInstance⟩
  change spec.successful p f _ P
  let : IsProbabilityMeasure (P : Measure ((algorithm p).Seed × ((i : ℕ) → O.Seed i))) := P.prop
  simp only [hex]
  refine ⟨measurable_const, integrable_const _, by simpa using hg, fun _ => p.δ,
    integrable_const _, by simp, fun _ => ⟨hp.2.2.2.2.2.le, fun v => ?_⟩⟩
  exact le_of_not_gt fun hv => hx.2 (eigenstep hp
    (NonlinearTemporalDiscrepancy.hessian_symmetric (hf.1.of_le (by norm_num)) x) _ v hv)

end LongTails.Proofs.PointwiseSaddleExecution
