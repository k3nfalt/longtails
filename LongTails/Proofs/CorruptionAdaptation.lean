import LongTails.Setups.EndpointStochasticStationarity
import LongTails.Proofs.CorruptionCoupling

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.StationaritySearch

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Proofs.HighProbabilityTwoPointFailure
open LongTails.Proofs.AbcHardExecution (coinCount)
open scoped RealInnerProductSpace

def fails (q : Params) (A : Algorithm (Space q.d) (Space q.d) (Space q.d)) (N : ℕ) :=
  ∃ (f : Space q.d → ℝ) (O : Oracle (Space q.d) (Space q.d)),
    LongTails.Setups.EndpointStochasticStationarity.spec.admissible q f O ∧ ¬ spec.successful q f
      (fun z : A.Seed × Tape O => execute O A (fun _ => N) z.1 z.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩

lemma imitate {E : Type} (u : E → E) (b : E → ℝ → E) (k : ℕ) (A : Algorithm E E E)
    (s : A.Seed) (w : ℕ → ℝ) (N : ℕ) (p : ℝ) (h : ∀ x r, p < r → b x r = u x)
    (hk : coinCount p w N ≤ k) :
    execute (forge u b k) A (fun _ => N) s w = execute (masked b) A (fun _ => N) s w := by
  classical
  let F := fun z : A.State × ℕ => (A.update z.1 (b (A.query z.1).2 (w z.2)), z.2+1)
  let X := fun i => (F^[i] (A.initial s, 0)).1
  have hn (i : ℕ) : (F^[i] (A.initial s, 0)).2 = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact congrArg Nat.succ ih
  have hx (i : ℕ) : X (i+1) = A.update (X i) (b (A.query (X i)).2 (w i)) := by
    unfold X
    rw [Function.iterate_succ_apply']
    dsimp only [F]
    rw [hn]
  rw [execute_indexed_of_answer (masked b) A N s w (fun i z => b z.2 (w i))
    (fun _ _ => rfl)]
  apply forged_execution u b k A s w N X rfl hx
  apply le_trans _ hk
  clear hk
  unfold changes
  induction N with
  | zero => simp [coinCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, coinCount]
    by_cases hh : w n ≤ p
    · rw [ite_eq_left hh]
      exact Nat.add_le_add ih (by split <;> decide)
    · rw [ite_eq_right hh, ite_eq_left (h _ _ (not_le.mp hh))]
      exact Nat.add_le_add_right ih _

lemma rare_failure (q : Params) (hv : LongTails.Setups.EndpointStochasticStationarity.spec.valid q) (hd : 0 < q.d)
    (A : Algorithm (Space q.d) (Space q.d) (Space q.d)) (N : ℕ)
    (hN : 256 * N * q.ε ^ 2 ≤ q.k * q.σ ^ 2) : fails q A N := by
  obtain ⟨⟨hL,_,_,he⟩,hr,_⟩ := hv
  let r : LongTails.Setups.HighDimensionalHighProbabilityStationarity.Params :=
    ⟨q.d,q.L,q.σ,q.Δ,4*q.ε,1/4,q.x0⟩
  have hr' : 0 < r.ε := by change 0 < 4*q.ε; positivity
  let f := hardObjective r hd 1
  let a := hardObjective r hd 0
  let b := hardReply r hd 1
  let p := revealLevel r.σ r.ε
  let O := forge (gradient a) b q.k
  have hb := measurable_hardReply r hd 1
  have hf : spec.admissible {q with k := 0} f (masked b) := by
    refine ⟨b, ⟨unif, inferInstanceAs (IsProbabilityMeasure unif)⟩, fun n w => w n,
      -(2*r.ε^2/r.L), clean_stream b hb, hardObjective_hasGradient r hd 1,
      hard_lipschitz r hd 1 hL, hard_lower r hd 1 (by norm_num) hL, ?_, hb,
      hardReply_integrable r hd 1 hr', hard_mean r hd 1 hr', hard_var_integrable r hd 1 hr',
      hard_variance r hd 1 (by norm_num) hr'⟩
    rw [show f q.x0 = 0 from objective_initial _ _ _ _ _]
    change 0 - -(2 * (4*q.ε)^2 / q.L) ≤ q.Δ
    rw [zero_sub, neg_neg, div_le_iff₀ hL]
    nlinarith [sq_nonneg q.ε]
  have ha : spec.admissible {q with σ := 0} a O := by
    apply forged_admissible q a b (hardObjective_hasGradient r hd 0)
      (hard_lipschitz r hd 0 hL) 0 _ _ hb
    · intro x
      simp only [a, hardObjective, HighProbabilityTwoPointFailure.objective, mul_zero, zero_mul, add_zero]
      exact mul_nonneg (by change 0 ≤ q.L/2; positivity) (mul_self_nonneg _)
    · rw [show a q.x0 = 0 from objective_initial _ _ _ _ _]
      nlinarith [sq_pos_of_pos he]
  have heq (x : Space q.d) (t : ℝ) (ht : p < t) : b x t = gradient a x := by
    unfold b a
    rw [hardObjective_gradient]
    simp [hardReply, HighProbabilityTwoPointFailure.reply, grad, reveal, not_le.mpr ht, p]
  have hsep (x : Space q.d) : 8*q.ε ≤ ‖gradient f x‖ + ‖gradient a x‖ := by
    have h : ‖gradient f x - gradient a x‖ = 8*q.ε := by
      unfold f a
      rw [hardObjective_gradient, hardObjective_gradient, grad, grad, ← sub_smul,
        norm_smul, unitVector_norm, mul_one, Real.norm_eq_abs]
      simp only [mul_one, mul_zero, zero_mul, add_zero, add_sub_cancel_left]
      change |2 * (4 * q.ε)| = _
      rw [abs_of_pos (by positivity)]
      ring
    exact h.ge.trans (norm_sub_le _ _)
  by_contra hfail
  unfold fails at hfail
  push Not at hfail
  let P := (A.law : Measure A.Seed).prod stream
  let U := fun z : A.Seed × (ℕ → ℝ) => execute (masked b) A (fun _ => N) z.1 z.2
  let V := fun z : A.Seed × (ℕ → ℝ) => execute O A (fun _ => N) z.1 z.2
  let F := fun z => ‖gradient f (U z)‖
  let G := fun z => ‖gradient a (V z)‖
  have hF : Integrable F P ∧ (∫ z, F z ∂P) ≤ q.ε := (hfail f (masked b) (Or.inl hf)).2
  have hG : Integrable G P ∧ (∫ z, G z ∂P) ≤ q.ε := (hfail a O (Or.inr ha)).2
  let C := fun w : ℕ → ℝ => (coinCount p w N : ℝ)
  have hp := revealLevel_pos (σ := r.σ) hr'
  have hp' := revealLevel_le_one r.σ r.ε hr'
  have hC : Integrable C stream := Integrable.of_bound
    (coinCount_measurable p N).aestronglyMeasurable N (Filter.Eventually.of_forall fun w => by
      simp only [C, Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast coinCount_le p w N)
  have hc : (∫ w, C w ∂stream) = N * p := coinCount_integral p hp.le hp' N
  have hm : MeasurePreserving Prod.snd P stream := measurePreserving_snd
  have hpt (z : A.Seed × (ℕ → ℝ)) :
      8*q.ε * (q.k+1 : ℝ) ≤ (q.k+1 : ℝ) * (F z + G z) + 8*q.ε * C z.2 := by
    by_cases h : coinCount p z.2 N ≤ q.k
    · have he' : V z = U z := imitate _ _ _ A z.1 z.2 N p heq h
      have hg : 8*q.ε ≤ F z + G z := by unfold F G; rw [he']; exact hsep _
      linarith [mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ q.k + 1),
        show 0 ≤ q.ε * C z.2 by unfold C; positivity]
    have hh : (q.k : ℝ) + 1 ≤ C z.2 := by
      unfold C
      exact_mod_cast (show q.k+1 ≤ coinCount p z.2 N from Nat.lt_of_not_ge h)
    have hfg : 0 ≤ (q.k+1 : ℝ) * (F z + G z) := by unfold F G; positivity
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  have h := integral_mono (integrable_const _) (((hF.1.add hG.1).const_mul _).add
    ((hm.integrable_comp_of_integrable hC).const_mul _)) hpt
  have hfg : Integrable (fun z => (q.k+1 : ℝ) * (F z + G z)) P := (hF.1.add hG.1).const_mul _
  have hcc : Integrable (fun z => 8*q.ε * C z.2) P := (hm.integrable_comp_of_integrable hC).const_mul _
  simp only [Pi.add_apply, Function.comp_apply] at h
  rw [integral_const, probReal_univ, one_smul, integral_add hfg hcc, integral_const_mul,
    integral_const_mul, integral_add hF.1 hG.1] at h
  have hh : (∫ z, C z.2 ∂P) = N * p := by
    have hmap := integral_map (μ := P) hm.measurable.aemeasurable (coinCount_measurable p N).aestronglyMeasurable
    rw [hm.map_eq] at hmap
    exact hmap.symm.trans hc
  have hnp : N * p ≤ (q.k : ℝ) / 4 := by
    change N * (4 * (4*q.ε)^2 / (q.σ^2 + 4 * (4*q.ε)^2)) ≤ _
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg q.k : (0:ℝ) ≤ _) (sq_nonneg q.ε)]
  rw [hh] at h
  linarith [mul_le_mul_of_nonneg_left hnp he.le,
    mul_le_mul_of_nonneg_left (add_le_add hF.2 hG.2) (by positivity : (0:ℝ) ≤ q.k+1),
    mul_nonneg he.le (Nat.cast_nonneg q.k : (0:ℝ) ≤ _)]

end

end LongTails.Proofs.CorruptionClippedSearch
