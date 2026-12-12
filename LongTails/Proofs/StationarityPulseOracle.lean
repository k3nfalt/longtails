import LongTails.Proofs.StationarityPulse
import LongTails.Proofs.StationaritySearch

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.StationarityPulseOracle

open LongTails.Proofs.StationarityPulse LongTails.Proofs.StationaritySearch
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.HighProbabilityTwoPointFailure
open LongTails.Setups.HighDimensionalHighProbabilityStationarity

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ}

def loss (P H : ℝ) (e : E) (i : Fin M) (x : E) :=
  P * H * primitive M (⟪e, x⟫ / P - i.val / (M : ℝ))

def field (P H : ℝ) (e : E) (i : Fin M) (x : E) :=
  (H * (mass M - signal i (⟪e, x⟫ / P))) • e

def sample (P H p : ℝ) (e : E) (i : Fin M) (x : E) (ω : ℝ) :=
  (H * (mass M - signal i (⟪e, x⟫ / P) * reveal p ω)) • e

lemma loss_grad {P : ℝ} (hP : 0 < P) (H : ℝ) (e : E) (hm : 1 ≤ (M : ℝ))
    (i : Fin M) (x : E) : HasGradientAt (loss P H e i) (field P H e i x) x := by
  let u := ⟪e, x⟫
  have hd : HasDerivAt (fun t : ℝ => P * H * primitive M (t / P - i.val / (M : ℝ)))
      (H * (mass M - signal i (u / P))) u := by
    have h := ((primitive_deriv hm _).comp u (((hasDerivAt_id' u).div_const P).sub_const
      (i.val / (M : ℝ)))).const_mul (P * H)
    convert h using 1
    · rfl
    unfold signal
    field_simp
  rw [hasGradientAt_iff_hasFDerivAt, field, map_smul]
  exact hd.comp_hasFDerivAt x (InnerProductSpace.toDual ℝ E e).hasFDerivAt

lemma loss_eq {P : ℝ} (hP : 0 < P) (H : ℝ) (e : E) (hm : 1 ≤ (M : ℝ))
    (i : Fin M) (x : E) : gradient (loss P H e i) x = field P H e i x :=
  (loss_grad hP H e hm i x).gradient

omit [CompleteSpace E] in
lemma field_lip {P H L : ℝ} (hP : 0 < P) (hH : 0 < H) {e : E} (he : ‖e‖ = 1)
    (hm : 1 ≤ (M : ℝ)) (hL : 2 * M * H ≤ L * P) (i : Fin M) (x y : E) :
    ‖field P H e i x - field P H e i y‖ ≤ L * ‖x - y‖ := by
  rw [field, field, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, ← mul_sub,
    sub_sub_sub_cancel_left, abs_mul, abs_of_pos hH]
  have h := pulse_lip hm (⟪e, y⟫ / P - i.val / (M : ℝ)) (⟪e, x⟫ / P - i.val / (M : ℝ))
  rw [sub_sub_sub_cancel_right] at h
  have hc := abs_real_inner_le_norm e (y - x)
  rw [he, one_mul, norm_sub_rev] at hc
  rw [← sub_div, ← inner_sub_right, abs_div, abs_of_pos hP] at h
  refine (mul_le_mul_of_nonneg_left h hH.le).trans ?_
  calc
    _ ≤ H * (2 * M * (‖x - y‖ / P)) := by gcongr
    _ = 2 * M * H * ‖x - y‖ / P := by ring
    _ ≤ _ := by rw [div_le_iff₀ hP]; nlinarith [mul_le_mul_of_nonneg_right hL (norm_nonneg (x - y))]

omit [CompleteSpace E] in
lemma sample_noise (P H p : ℝ) (e : E) (i : Fin M) (x : E) (ω : ℝ) :
    sample P H p e i x ω - field P H e i x =
      ((-H * signal i (⟪e, x⟫ / P)) * (reveal p ω - 1)) • e := by
  rw [sample, field, ← sub_smul]
  congr 1
  ring

lemma sample_mean (P H : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (e : E) (i : Fin M) (x : E) :
    Integrable (sample P H p e i x) unif ∧
      ∫ ω, sample P H p e i x ω ∂unif = field P H e i x := by
  have h : sample P H p e i x = fun ω => field P H e i x +
      ((-H * signal i (⟪e, x⟫ / P)) * (reveal p ω - 1)) • e := by
    funext ω
    rw [← sample_noise]
    abel
  have hi : Integrable (fun ω => ((-H * signal i (⟪e, x⟫ / P)) * (reveal p ω - 1)) • e) unif :=
    (((reveal_integrable hp).sub (integrable_const 1)).const_mul
    (-H * signal i (⟪e, x⟫ / P))).smul_const e
  rw [h]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_smul_const, integral_const_mul, integral_sub (reveal_integrable hp)
      (integrable_const _), reveal_integral hp hp', integral_const, probReal_univ, one_smul]
  simp

omit [CompleteSpace E] in
lemma sample_var {P H p σ : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hσ : H ^ 2 * (1 / p - 1) ≤ σ ^ 2) {e : E} (he : ‖e‖ = 1)
    (hm : 1 ≤ (M : ℝ)) (i : Fin M) (x : E) :
    Integrable (fun ω => ‖sample P H p e i x ω - field P H e i x‖ ^ 2) unif ∧
      ∫ ω, ‖sample P H p e i x ω - field P H e i x‖ ^ 2 ∂unif ≤ σ ^ 2 := by
  simp only [sample_noise, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]
  constructor
  · refine (Integrable.of_bound (((measurable_reveal _).sub_const 1).pow_const 2).aestronglyMeasurable
      ((1 / p + 1) ^ 2) ?_).const_mul _
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (by rw [abs_one]; linarith [reveal_bounded p ω hp])) 2
  · rw [integral_const_mul, reveal_sq_integral hp hp']
    have hr : 0 ≤ 1 / p - 1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
    have hs : signal i (⟪e, x⟫ / P) ^ 2 ≤ 1 := by
      simpa [signal] using pow_le_pow_left₀ (pulse_nonneg _ _) (pulse_le hm (⟪e, x⟫ / P - i.val / (M : ℝ))) 2
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg H) hs) hr).trans hσ

omit [CompleteSpace E] in
lemma loss_bound {P H : ℝ} (hP : 0 < P) (hH : 0 < H) (e : E)
    (hm : 1 ≤ (M : ℝ)) (i : Fin M) (x : E) :
    |loss P H e i x| ≤ P * H * (1 / M) := by
  rw [loss, abs_mul, abs_of_pos (mul_pos hP hH)]
  exact mul_le_mul_of_nonneg_left (primitive_bound hm _) (by positivity)

lemma admissible (q : Params) {P H p : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hp : 0 < p) (hp' : p ≤ 1) {e : EuclideanSpace ℝ (Fin q.d)} (he : ‖e‖ = 1)
    (hm : 1 ≤ (M : ℝ)) (i : Fin M) (hL : 2 * M * H ≤ q.L * P)
    (hΔ : 2 * (P * H * (1 / M)) ≤ q.Δ) (hσ : H ^ 2 * (1 / p - 1) ≤ q.σ ^ 2) :
    spec.admissible q (loss P H e i) (masked (sample P H p e i)) := by
  let f := loss P H e i
  let a := sInf (Set.range f)
  have hb : BddBelow (Set.range f) := by
    refine ⟨-(P * H * (1 / M)), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (loss_bound hP hH e hm i x)).1
  have ha : -(P * H * (1 / M)) ≤ a := by
    apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (loss_bound hP hH e hm i x)).1
  refine ⟨sample P H p e i, ⟨unif, inferInstanceAs (IsProbabilityMeasure unif)⟩,
    ⟨stream, inferInstanceAs (IsProbabilityMeasure stream)⟩, a, stream_iid, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only [toGeneral]
  · intro x
    erw [loss_eq hP H e hm]
    exact loss_grad hP H e hm i x
  · intro x y
    erw [loss_eq hP H e hm, loss_eq hP H e hm]
    exact field_lip hP hH he hm hL i x y
  · exact fun x => csInf_le hb (Set.mem_range_self x)
  · intro η hη
    by_contra! h
    have hle : a + η ≤ a := by
      apply le_csInf (Set.range_nonempty f)
      rintro _ ⟨x, rfl⟩
      exact h x
    linarith
  · linarith [(abs_le.mp (loss_bound hP hH e hm i q.x0)).2]
  · have hc : Continuous (fun x => signal i (⟪e, x⟫ / P)) :=
      (pulse_continuous hm).comp (by fun_prop : Continuous
        (fun x => ⟪e, x⟫ / P - i.val / (M : ℝ)))
    exact (measurable_const.mul (measurable_const.sub ((hc.measurable.comp measurable_fst).mul
      ((measurable_reveal p).comp measurable_snd)))).smul_const e
  · exact fun x => (sample_mean P H hp hp' e i x).1
  · intro x
    erw [loss_eq hP H e hm]
    exact (sample_mean P H hp hp' e i x).2
  · intro x
    erw [loss_eq hP H e hm]
    exact (sample_var hp hp' hσ he hm i x).1
  · intro x
    erw [loss_eq hP H e hm]
    exact (sample_var hp hp' hσ he hm i x).2

end

end LongTails.Proofs.StationarityPulseOracle
