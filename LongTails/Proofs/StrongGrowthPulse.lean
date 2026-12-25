import LongTails.Proofs.StrongGrowthMask

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.StrongGrowthPulse

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open StrongGrowthGrid StationarityPulse StrongGrowthMask AbcHardOracle AbcLowerMeasure
open LongTails.Setups.StrongGrowthConfidence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M K : ℕ}

lemma loss_grad {P : ℝ} (hP : 0 < P) (H : ℝ) (e : E) (hm : 1 ≤ (M : ℝ))
    (i : Fin (M * K)) (x : E) : HasGradientAt (shiftedLoss P H e i) (vector P H e i x) x := by
  let u := ⟪e, x⟫
  have hd : HasDerivAt (fun t : ℝ => P * H * primitive M (t / P - offset M K i))
      (H * (mass M - height M K (u / P) i)) u := by
    have h := ((primitive_deriv hm _).comp u (((hasDerivAt_id' u).div_const P).sub_const
      (offset M K i))).const_mul (P * H)
    convert h using 1
    · rfl
    unfold height
    field_simp
  rw [hasGradientAt_iff_hasFDerivAt, vector, gap, height, coord, map_smul]
  exact hd.comp_hasFDerivAt x (InnerProductSpace.toDual ℝ E e).hasFDerivAt

lemma loss_eq {P : ℝ} (hP : 0 < P) (H : ℝ) (e : E) (hm : 1 ≤ (M : ℝ))
    (i : Fin (M * K)) (x : E) : gradient (shiftedLoss P H e i) x = vector P H e i x :=
  (loss_grad hP H e hm i x).gradient

omit [CompleteSpace E] in
lemma field_lip {P H L : ℝ} (hP : 0 < P) (hH : 0 < H) {e : E} (he : ‖e‖ = 1)
    (hm : 1 ≤ (M : ℝ)) (hL : 2 * M * H ≤ L * P) (i : Fin (M * K)) (x y : E) :
    ‖vector P H e i x - vector P H e i y‖ ≤ L * ‖x - y‖ := by
  simp only [vector, gap, height, coord]
  rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, ← mul_sub,
    sub_sub_sub_cancel_left, abs_mul, abs_of_pos hH]
  have h := pulse_lip hm (⟪e, y⟫ / P - offset M K i) (⟪e, x⟫ / P - offset M K i)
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
lemma loss_bound {P H : ℝ} (hP : 0 < P) (hH : 0 < H) (e : E)
    (hm : 1 ≤ (M : ℝ)) (i : Fin (M * K)) (x : E) :
    |shiftedLoss P H e i x| ≤ P * H * (1 / M) := by
  rw [shiftedLoss, abs_mul, abs_of_pos (mul_pos hP hH)]
  exact mul_le_mul_of_nonneg_left (primitive_bound hm _) (by positivity)

lemma vector_moments {B : ℝ} (hB : 0 < B) {e : E} (he : ‖e‖ = 1) (P H : ℝ)
    (hm : 1 ≤ (M : ℝ)) (i : Fin (M * K)) (x : E) :
    Integrable (oracleValue P H B e i x) (unif.prod unif) ∧
    (∫ w, oracleValue P H B e i x w ∂unif.prod unif) = vector P H e i x ∧
    Integrable (fun w => ‖oracleValue P H B e i x w - vector P H e i x‖ ^ 2) (unif.prod unif) ∧
    (∫ w, ‖oracleValue P H B e i x w - vector P H e i x‖ ^ 2 ∂unif.prod unif) ≤
      B * ‖vector P H e i x‖ ^ 2 := by
  let s := height M K (coord P e x) i
  have hs : s ^ 2 ≤ 1 := by
    simpa only [one_pow, s, height] using pow_le_pow_left₀ (pulse_nonneg _ _) (show s ≤ 1 from pulse_le hm _) 2
  obtain ⟨hi, ha, hv, hb⟩ := scalar_moments hB (mass M) s hs
  refine ⟨(hi.const_mul H).smul_const e, ?_, ?_⟩
  · unfold oracleValue
    rw [integral_smul_const, integral_const_mul, ha]
    rfl
  simp only [oracleValue, vector, gap, ← sub_smul, ← mul_sub, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul, mul_left_comm B]
  exact ⟨hv.const_mul (H ^ 2), mul_le_mul_of_nonneg_left hb (sq_nonneg H)⟩

lemma admissible (q : Params) {P H : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hB : 0 < q.B) {e : EuclideanSpace ℝ (Fin q.d)} (he : ‖e‖ = 1)
    (hm : 1 ≤ (M : ℝ)) (i : Fin (M * K)) (hL : 2 * M * H ≤ q.L * P)
    (hΔ : 2 * (P * H * (1 / M)) ≤ q.Δ) :
    spec.admissible q (shiftedLoss P H e i) (instrument (oracleValue P H q.B e i)) := by
  let f := shiftedLoss P H e i
  let a := sInf (Set.range f)
  have hb : BddBelow (Set.range f) := by
    refine ⟨-(P * H * (1 / M)), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (loss_bound hP hH e hm i x)).1
  have ha : -(P * H * (1 / M)) ≤ a := by
    apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (loss_bound hP hH e hm i x)).1
  refine ⟨ℝ × ℝ, inferInstance, oracleValue P H q.B e i,
    ⟨unif.prod unif, inferInstanceAs (IsProbabilityMeasure (unif.prod unif))⟩,
    (instrument (oracleValue P H q.B e i)).law, a,
    OracleTemplate.StochasticGeneralized.infinitePi_iid (unif.prod unif), rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only [Params.model, Params.abc,
    LongTails.Setups.HighDimensionalAbcNoiseNonconvex.toGeneral]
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
  · let X := EuclideanSpace ℝ (Fin q.d) × ℝ × ℝ
    have hh : Measurable (fun w : X => height M K (coord P e w.1) i) :=
      (pulse_continuous hm).measurable.comp
        (show Measurable (fun w : X => ⟪e, w.1⟫ / P - offset M K i) by unfold X; fun_prop)
    have hr : Measurable (fun w : X => chance (min q.B 1)
        (mass M - height M K (coord P e w.1) i)) :=
      measurable_const.div (measurable_const.add (measurable_const.mul
        ((measurable_const.sub hh).pow_const 2)))
    have hc : Measurable (fun w : X => coin (chance (min q.B 1)
        (mass M - height M K (coord P e w.1) i)) w.2.2) := Measurable.ite (measurableSet_le (measurable_snd.comp
      (measurable_snd : Measurable (Prod.snd : X → ℝ × ℝ))) hr)
      ((measurable_const (a := (1 : ℝ))).div hr) (measurable_const (a := (0 : ℝ)))
    exact ((measurable_const (a := H)).mul (((coin_measurable (gate q.B)).comp
      (measurable_fst.comp measurable_snd)).mul
        ((measurable_const (a := mass M)).sub (hh.mul hc)))).smul_const e
  · exact fun x => (vector_moments hB he P H hm i x).1
  · intro x
    erw [loss_eq hP H e hm]
    exact (vector_moments hB he P H hm i x).2.1
  · intro x
    erw [loss_eq hP H e hm]
    exact (vector_moments hB he P H hm i x).2.2.1
  · intro x
    erw [loss_eq hP H e hm]
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    exact (vector_moments hB he P H hm i x).2.2.2

end LongTails.Proofs.StrongGrowthPulse
