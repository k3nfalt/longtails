import LongTails.Proofs.PointwiseSospComplexity
import LongTails.Proofs.Execution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace LongTails.Proofs.PointwiseSospExecution

open LongTails.Setups.PointwiseHessianSosp LongTails.Algorithms.PointwiseHessianSosp
open PointwiseSospComplexity PointwiseSospEscape OracleTemplate MeasureTheory

variable {p : Params}

noncomputable def reply (f : Point p → ℝ) (x : Point p) : Reply p :=
  (f x, gradient f x, fderiv ℝ (gradient f) x)

noncomputable def next (p : Params) (f : Point p → ℝ) (x : Point p) : Point p :=
  step p x (gradient f x) (fderiv ℝ (gradient f) x)

def finished (p : Params) (f : Point p → ℝ) (x : Point p) : Prop :=
  ‖gradient f x‖ ≤ tolerance p ∧ defect (p := p) (fderiv ℝ (gradient f) x) ≤ p.δ

noncomputable def credit (p : Params) (f : Point p → ℝ) (x : Point p) : ℝ :=
  if ‖gradient f x‖ ≤ tolerance p then gain p else 0

open LongTails.Algorithms.PointwiseHessianModelFlow in
lemma flow_progress {q : LongTails.Setups.PointwiseHessianStationarity.Params}
    (hp : LongTails.Setups.PointwiseHessianStationarity.broadSpec.valid q)
    {f : LongTails.Setups.PointwiseHessianStationarity.Point q → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ q.L₀ + q.L₁ * ‖gradient f x‖)
    (x : LongTails.Setups.PointwiseHessianStationarity.Point q) (hx : ¬ ‖gradient f x‖ ≤ q.ε) :
    let y := LongTails.Algorithms.PointwiseHessianModelFlow.output
      (LongTails.Algorithms.PointwiseHessianModelFlow.step q x (gradient f x) (fderiv ℝ (gradient f) x))
    (‖gradient f y‖ ≤ q.ε ∧ f y ≤ f x) ∨ f y + 3 / 4 * energyCap q ≤ f x := by
  obtain ⟨he, hd⟩ := HessianModelFlowDescent.stopped_estimates hp hf hT x (lt_of_not_ge hx)
  let g := gradient f x
  let H := fderiv ℝ (gradient f) x
  let τ := stopTime q g H
  obtain ⟨ht, _, hend⟩ := HessianModelFlowPath.stop_spec g H hp (lt_of_not_ge hx)
  unfold LongTails.Algorithms.PointwiseHessianModelFlow.step
  rw [ite_eq_right hx]
  dsimp only
  split_ifs <;> change (‖gradient f (x + displacement g H τ)‖ ≤ q.ε ∧
    f (x + displacement g H τ) ≤ f x) ∨ f (x + displacement g H τ) + 3 / 4 * energyCap q ≤ f x
  all_goals
    rcases hend with hv | hc
    · have htol : q.ε / 15 + q.ε / 2 ≤ q.ε := by linarith only [hp.2.2.2.2.2]
      have henergy : 0 ≤ energy g H τ :=
        intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
      exact Or.inl ⟨(norm_le_norm_sub_add _ _).trans ((add_le_add he hv).trans htol),
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) henergy)).trans hd⟩
    · right
      rw [← hc]
      exact hd

lemma progress (hp : regular p) {f : Point p → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖)
    (x : Point p) (hn : ¬finished p f x) :
    credit p f x + gain p ≤ 2 * (f x - f (next p f x)) + credit p f (next p f x) := by
  have hg := gain_pos hp
  have hnn (y : Point p) : 0 ≤ credit p f y := by
    unfold credit
    split_ifs <;> linarith
  by_cases hx : ‖gradient f x‖ ≤ tolerance p
  · have hm : ¬defect (p := p) (fderiv ℝ (gradient f) x) ≤ p.δ := fun h => hn ⟨hx, h⟩
    have hd : f (next p f x) + gain p ≤ f x := by
      rw [next, step, ite_eq_left hx, ite_eq_right hm]
      exact (add_le_add le_rfl (gain_escape hp)).trans (escape_descent hp hf hT x hx hm)
    have hc : credit p f x = gain p := ite_eq_left hx
    linarith [hnn (next p f x)]
  have hs : (‖gradient f (next p f x)‖ ≤ tolerance p ∧ f (next p f x) ≤ f x) ∨
      f (next p f x) + 3 / 4 * LongTails.Algorithms.PointwiseHessianModelFlow.energyCap (flow p)
        ≤ f x := by
    rw [next, step, ite_eq_right hx]
    exact flow_progress (flow_valid hp) hf hT x hx
  have hc : credit p f x = 0 := ite_eq_right hx
  rcases hs with ⟨hy,hd⟩ | hd
  · have hcy : credit p f (next p f x) = gain p := ite_eq_left hy
    linarith only [hc, hcy, hd]
  · linarith only [hc, hd, hg, gain_flow hp, hnn (next p f x)]

lemma invariant (hp : regular p) (f : Point p → ℝ) (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖)
    (k : ℕ) :
    let x := (next p f)^[k] 0
    finished p f x ∨ (k : ℝ) * gain p ≤ 2 * (f 0 - f x) + credit p f x := by
  induction k with
  | zero =>
    right
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_self, mul_zero, zero_add]
    unfold credit
    split_ifs <;> linarith [gain_pos hp]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let x := (next p f)^[k] 0
    by_cases hx : finished p f x
    · left
      change finished p f (next p f x)
      rw [next, step, ite_eq_left hx.1, ite_eq_left hx.2]
      exact hx
    · right
      have hi := ih.resolve_left hx
      change ((k + 1 : ℕ) : ℝ) * gain p ≤ 2 * (f 0 - f (next p f x)) + credit p f (next p f x)
      change (k : ℝ) * gain p ≤ 2 * (f 0 - f x) + credit p f x at hi
      push_cast
      linarith [progress hp hf hT x hx]

lemma success (hp : regular p) (f : Point p → ℝ) (O : Oracle (Point p) (Reply p))
    (hf : spec.admissible p f O) (k : ℕ) (hk : 2 * p.Δ + gain p < k * gain p) :
    spec.successful p f (fun ω : (algorithm p).Seed × ((i : ℕ) → O.Seed i) =>
      execute O (algorithm p) (fun _ => k) ω.1 ω.2)
      ⟨((algorithm p).law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  let x := (next p f)^[k] 0
  have hex (seed : (algorithm p).Seed) (ξ : (i : ℕ) → O.Seed i) :
      execute O (algorithm p) (fun _ => k) seed ξ = output p x := by
    rw [execute_eq_of_answer_eq O (reply f) (fun hist q u => hf.2.2.2 hist u q), execute_iterate]
    rfl
  have hfin : finished p f x := by
    refine (invariant hp f hf.1 hf.2.1 k).resolve_right ?_
    have hc : credit p f x ≤ gain p := by
      unfold credit
      split_ifs <;> linarith [gain_pos hp]
    change ¬ (k : ℝ) * gain p ≤ 2 * (f 0 - f x) + credit p f x
    linarith [hf.2.2.1 x]
  let P : ProbabilityMeasure ((algorithm p).Seed × ((i : ℕ) → O.Seed i)) :=
    ⟨((algorithm p).law : Measure _).prod (O.law : Measure _), inferInstance⟩
  change spec.successful p f _ P
  let : IsProbabilityMeasure (P : Measure ((algorithm p).Seed × ((i : ℕ) → O.Seed i))) := P.prop
  have hg : ‖gradient f x‖ ≤ p.ε := hfin.1.trans (min_le_left _ _)
  simp only [hex, output]
  exact ⟨measurable_const, integrable_const _, by simpa using hg, integrable_const _,
    by simpa using hfin.2⟩

end LongTails.Proofs.PointwiseSospExecution
