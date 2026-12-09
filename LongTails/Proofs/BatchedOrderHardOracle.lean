import LongTails.Setups.BatchedOrderConvex
import LongTails.Proofs.BatchedOrderIndistinguishability
import LongTails.Proofs.BatchedOrderBernoulli
import LongTails.Proofs.BlumGladyshevTesting
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory OracleTemplate
open LongTails.Setups.BatchedOrderConvex

namespace LongTails.Proofs.BatchedOrderHardOracle

open BatchedOrderIndistinguishability

noncomputable def loss (p : Params) (i : Fin p.d) (u : ℝ) (high : Bool)
    (x : Ball p) (z : Bool) : ℝ := (u * x.val i) * slope p.B high z

noncomputable def objective (p : Params) (i : Fin p.d) (u : ℝ) (high : Bool)
    (x : Point p) : ℝ := (u * x i) * meanSlope p.B high

lemma compare_block (p : Params) (hB : 0 < p.B) (i : Fin p.d) (u : ℝ) (x y : Ball p)
    {b : ℕ} (hb : b ≤ p.B) (s : Fin b → Bool) :
    (∑ j, loss p i u false x (s j) ≤ ∑ j, loss p i u false y (s j)) ↔
      (∑ j, loss p i u true x (s j) ≤ ∑ j, loss p i u true y (s j)) := by
  simp only [loss, ← Finset.mul_sum]
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
    sum_slope_compare hB (List.ofFn s) (by simpa using hb) (u * x.val i) (u * y.val i)

lemma same_oracle (p : Params) (hB : 0 < p.B) (i : Fin p.d) (u : ℝ)
    (P : ProbabilityMeasure (ℕ → Bool)) :
    orderOracle p P (loss p i u false) = orderOracle p P (loss p i u true) := by
  unfold orderOracle
  congr 1
  funext h query z
  rcases query with ⟨ch, _ | ⟨x, y⟩⟩
  · rfl
  · let s := fun j : Fin (blockLength p h) =>
      z ⟨j.val, j.isLt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    change some (decide (∑ j, loss p i u false x (s j) ≤ ∑ j, loss p i u false y (s j))) =
      some (decide (∑ j, loss p i u true x (s j) ≤ ∑ j, loss p i u true y (s j)))
    apply congrArg some
    apply decide_eq_decide.mpr
    exact compare_block p hB i u x y ((min_le_left _ _).trans (min_le_left _ _)) s

noncomputable def rareChance (cap : ℕ) (h : 0 < cap) : unitInterval :=
  ⟨1 / (4 * (cap : ℝ)), by
    have hb : (1 : ℝ) ≤ cap := by exact_mod_cast h
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith⟩

lemma centered_slope (cap : ℕ) (h : 0 < cap) (high bit : Bool) :
    slope cap high bit - meanSlope cap high =
      ((if high then 8 else 2) * (cap : ℝ) + 1) *
        (BatchedOrderBernoulli.flag bit - (rareChance cap h : ℝ)) := by
  cases high <;> cases bit <;> simp [BatchedOrderBernoulli.flag, BatchedOrderIndistinguishability.slope, meanSlope, rareChance] <;> ring

lemma meanSlope_abs {cap : ℕ} (h : 0 < cap) (high : Bool) : |meanSlope cap high| ≤ 2 := by
  have hb : (1 : ℝ) ≤ cap := by exact_mod_cast h
  rw [abs_le]
  cases high <;> simp [meanSlope, BatchedOrderIndistinguishability.slope] <;> constructor <;> field_simp <;> nlinarith

lemma convex_objective (p : Params) (i : Fin p.d) (u : ℝ) (high : Bool) :
    ConvexOn ℝ (Metric.closedBall 0 p.R) (objective p i u high) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [objective, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact le_of_eq (by ring)

lemma lipschitz_objective (p : Params) (hB : 0 < p.B) (i : Fin p.d) {u : ℝ} (hu : 0 ≤ u)
    (high : Bool) (hL : 2 * u ≤ p.L) (x y : Ball p) :
    |objective p i u high x.val - objective p i u high y.val| ≤ p.L * dist x y := by
  have hd : |x.val i - y.val i| ≤ dist x y := PiLp.dist_apply_le x.val y.val i
  calc
    _ = |meanSlope p.B high| * u * |x.val i - y.val i| := by
      rw [show objective p i u high x.val - objective p i u high y.val =
        (meanSlope p.B high * u) * (x.val i - y.val i) by unfold objective; ring,
        abs_mul, abs_mul, abs_of_nonneg hu]
    _ ≤ p.L * dist x y := by
      exact mul_le_mul ((mul_le_mul_of_nonneg_right (meanSlope_abs hB high) hu).trans hL)
        hd (abs_nonneg _) (by linarith)

lemma noise_norm (p : Params) (hB : 0 < p.B) (hq : 1 ≤ p.q) (i : Fin p.d)
    {u : ℝ} (hu : 0 ≤ u) (high : Bool) (x y : Ball p) :
    eLpNorm (fun z => loss p i u high x z - loss p i u high y z -
      (objective p i u high x.val - objective p i u high y.val)) p.q
        (ProbabilityTheory.bernoulliMeasure true false (rareChance p.B hB)) ≤
      ENNReal.ofReal (2 * (8 * (p.B : ℝ) + 1) * u *
        (rareChance p.B hB : ℝ) ^ (1 / p.q.toReal) * dist x y) := by
  let w := rareChance p.B hB
  let c : ℝ := (if high then 8 else 2) * (p.B : ℝ) + 1
  let A := u * (x.val i - y.val i) * c
  have hid : (fun z => loss p i u high x z - loss p i u high y z -
        (objective p i u high x.val - objective p i u high y.val)) =
      A • (fun z => BatchedOrderBernoulli.flag z - (w : ℝ)) := by
    funext z
    change _ = A * (BatchedOrderBernoulli.flag z - (w : ℝ))
    calc
      _ = u * (x.val i - y.val i) * (slope p.B high z - meanSlope p.B high) := by
        unfold loss objective; ring
      _ = _ := by rw [centered_slope p.B hB]; dsimp [A, c, w]; ring
  rw [hid, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  refine (mul_le_mul_right (BatchedOrderBernoulli.centered_flag_norm w hq) _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg A)]
  apply ENNReal.ofReal_le_ofReal
  have hc : 0 ≤ c ∧ c ≤ 8 * (p.B : ℝ) + 1 := by
    cases high <;> constructor <;> simp only [c, Bool.false_eq_true, ↓reduceIte] <;> linarith [Nat.cast_nonneg (α := ℝ) p.B]
  have hd : |x.val i - y.val i| ≤ dist x y := PiLp.dist_apply_le x.val y.val i
  rw [show |A| = u * |x.val i - y.val i| * c by
    simp [A, abs_mul, abs_of_nonneg hu, abs_of_nonneg hc.1]]
  calc
    _ = 2 * c * u * (w : ℝ) ^ (1 / p.q.toReal) * |x.val i - y.val i| := by ring
    _ ≤ _ := by
      have hw := Real.rpow_nonneg (rareChance p.B hB).property.1 (1 / p.q.toReal)
      dsimp only [w]
      gcongr
      exact hc.2

lemma admissible_hard (p : Params) (hB : 0 < p.B) (hq : 1 ≤ p.q) (i : Fin p.d)
    {u : ℝ} (hu : 0 ≤ u) (hL : 2 * u ≤ p.L)
    (hG : 2 * (8 * (p.B : ℝ) + 1) * u *
      (rareChance p.B hB : ℝ) ^ (1 / p.q.toReal) ≤ p.G) (high : Bool) :
    admissible p (objective p i u high)
      (orderOracle p (BlumGladyshevTesting.stream (rareChance p.B hB)) (loss p i u high)) := by
  let w := rareChance p.B hB
  refine ⟨convex_objective p i u high, lipschitz_objective p hB i hu high hL, Bool,
    inferInstance, BlumGladyshevTesting.marginal w, BlumGladyshevTesting.stream w,
    loss p i u high, StochasticGeneralized.infinitePi_iid _, ?_, ?_, ?_, rfl⟩
  · have hcoord : Continuous (fun x : Ball p => x.val i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hbit : Measurable (BatchedOrderIndistinguishability.slope p.B high) :=
      Measurable.of_discrete
    exact (measurable_const.mul (hcoord.measurable.comp measurable_fst)).mul
      (hbit.comp measurable_snd)
  · intro x
    refine ⟨ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _, ?_⟩
    rw [show (BlumGladyshevTesting.marginal w : Measure Bool) =
      ProbabilityTheory.bernoulliMeasure true false w by rfl, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [loss, objective, meanSlope, smul_eq_mul, w, rareChance]
    ring
  · intro x y
    exact (noise_norm p hB hq i hu high x y).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hG dist_nonneg))

end LongTails.Proofs.BatchedOrderHardOracle
