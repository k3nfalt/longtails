import LongTails.Algorithms.SeparableLogisticPublicCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate

namespace LongTails.Proofs.SeparableLogisticPublicGeometry

lemma continuous_loss (p : Params) : Continuous (loss p) := by
  unfold loss
  fun_prop (disch := intro x; positivity)

lemma continuous_gradient (p : Params) : Continuous (gradient p) := by
  unfold gradient
  fun_prop

lemma continuous_next (p : Params) :
    Continuous (fun z : ℝ × Point p => next p z.1 z.2) := by
  unfold next
  exact continuous_snd.sub (continuous_fst.smul ((continuous_gradient p).comp continuous_snd))

lemma continuous_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Quadratic E) : Continuous q.value := by
  unfold Quadratic.value
  fun_prop

lemma value_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Quadratic E) (w v : E) (x : ℝ) :
    q.value (w - x • v) = q.value w +
      x * (2 * q.curvature * ⟪w, v⟫ - ⟪q.linear, v⟫) -
      q.curvature * ‖v‖ ^ 2 * x ^ 2 := by
  simp only [Quadratic.value, inner_sub_right, real_inner_smul_right, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma lower_on_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Quadratic E) (hc : 0 ≤ q.curvature) (w v : E) {a b x d : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (ha : d < q.value (w - a • v))
    (hb : d < q.value (w - b • v)) : d < q.value (w - x • v) := by
  rcases eq_or_lt_of_le (hax.trans hxb) with e | hab
  · have : x = a := by linarith
    simpa only [this] using ha
  simp only [value_line] at ha hb ⊢
  let c := q.curvature * ‖v‖ ^ 2
  let s := 2 * q.curvature * ⟪w, v⟫ - ⟪q.linear, v⟫
  let h := q.value w
  change d < h + a * s - c * a ^ 2 at ha
  change d < h + b * s - c * b ^ 2 at hb
  change d < h + x * s - c * x ^ 2
  have hc' : 0 ≤ c := mul_nonneg hc (sq_nonneg _)
  by_contra! hbad
  have hpos : 0 < (b-x)*(h+a*s-c*a^2-d)+(x-a)*(h+b*s-c*b^2-d) := by
    rcases eq_or_lt_of_le hax with rfl | hx
    · simpa using mul_pos (sub_pos.mpr hab) (sub_pos.mpr ha)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr ha.le))
        (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hb))
  have hneg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (sub_nonpos.mpr hbad)
  nlinarith only [hpos, hneg, mul_nonneg (mul_nonneg hc' (sub_nonneg.mpr hab.le))
    (mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb))]

lemma rowBound_nonneg (p : Params) : 0 ≤ rowBound p := by unfold rowBound; positivity

lemma norm_gradient_le (p : Params) (w : Point p) : ‖gradient p w‖ ≤ rowBound p := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  rw [gradient, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  unfold rowBound
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.sigmoid_le_one _)

lemma path_norm (p : Params) {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    ‖(next p η)^[k] 0‖ ≤ k * η * rowBound p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, add_mul]
    apply (norm_sub_le _ _).trans
    apply add_le_add ih
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (norm_gradient_le p _) hη

lemma path_mem (p : Params) {η b : ℝ} (hη : 0 ≤ η) (hb : η ≤ b) {j k : ℕ} (hj : j ≤ k) :
    (next p η)^[j] 0 ∈ domain p k b := by
  rw [domain, Metric.mem_closedBall, dist_zero_right]
  have h := path_norm p hη j
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hj) hb hη (Nat.cast_nonneg k)) (rowBound_nonneg p)
  linarith

end LongTails.Proofs.SeparableLogisticPublicGeometry
