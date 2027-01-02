import LongTails.Proofs.AbcHardExecution
import LongTails.Setups.SampleDependentAsync

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry


variable {n d : ℕ}

def excess (r : ℝ) := max r 0 ^ 2

lemma excess_deriv (r : ℝ) : HasDerivAt excess (2 * max r 0) r := by
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  rcases lt_trichotomy r 0 with hr|hr|hr
  · rw [max_eq_right hr.le,mul_zero]
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with x hx
    simp [excess,max_eq_right (le_of_lt (show x < 0 from hx))]
  · subst r
    rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx; simp [excess,max_eq_right (show x ≤ 0 from hx)]
      · simp [excess]
    · have h0 := h 0
      rw [mul_zero] at h0
      apply h0.hasDerivWithinAt.congr
      · intro x hx; simp [excess,max_eq_left (show 0 ≤ x from hx)]
      · simp [excess]
  · rw [max_eq_left hr.le]
    apply (h r).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact congrArg (· ^ 2) (max_eq_left (le_of_lt (show 0 < x from hx)))

def shrink (n : ℕ) (x : Space d) :=
  (max (‖x‖ - 2*radius n) 0 / ‖x‖) • x

def cut (n : ℕ) (x : Space d) := (2 / radius n) • shrink n x

def tailCost (n : ℕ) (x : Space d) := (1 / radius n) * excess (‖x‖ - 2*radius n)

lemma tail_deriv (n : ℕ) (x : Space d) :
    HasGradientAt (tailCost n) (cut n x) x := by
  have hr := radius_pos n
  rw [hasGradientAt_iff_hasFDerivAt]
  by_cases hx : x = 0
  · subst x
    simp only [cut,shrink,smul_zero,map_zero]
    apply (hasFDerivAt_const (0 : ℝ) (0 : Space d)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Space d) (show 0 < 2*radius n by positivity)]
      with y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    simp [tailCost,excess,max_eq_right (sub_nonpos.mpr hy.le)]
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (by simpa using hx)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hn
  have hh := ((excess_deriv (‖x‖ - 2*radius n)).comp_hasFDerivAt x
    (hn.sub_const (2*radius n))).const_mul (1/radius n)
  convert hh using 1
  · rfl
  ext v
  simp only [cut,shrink,InnerProductSpace.toDual_apply_apply,smul_apply,smul_eq_mul,
    innerSL_apply_apply,real_inner_smul_left,nsmul_eq_mul,Nat.cast_ofNat]
  have hx' := norm_pos_iff.mpr hx
  field_simp

lemma shrink_far (n : ℕ) (x : Space d) (hx : 2*radius n ≤ ‖x‖) :
    shrink n x = x - (2*radius n / ‖x‖) • x := by
  have hr := radius_pos n
  have hp : 0 < ‖x‖ := by linarith
  rw [shrink,max_eq_left (by linarith),sub_div,div_self hp.ne',sub_smul,one_smul]

lemma shrink_near (n : ℕ) (x : Space d) (hx : ‖x‖ ≤ 2*radius n) :
    shrink n x = 0 := by simp [shrink, max_eq_right (sub_nonpos.mpr hx)]

lemma shrink_lip (n : ℕ) (x y : Space d) : ‖shrink n x - shrink n y‖ ≤ 3 * ‖x-y‖ := by
  wlog h : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [norm_sub_rev,norm_sub_rev x y]
    exact this y x (le_of_not_ge h)
  have hr := radius_pos n
  have ht := norm_sub_norm_le y x
  rw [norm_sub_rev y x] at ht
  by_cases hy : ‖y‖ ≤ 2 * radius n
  · rw [shrink_near n y hy,shrink_near n x (h.trans hy),sub_zero,norm_zero]
    positivity
  have hyp : 0 < ‖y‖ := by linarith
  by_cases hx : ‖x‖ ≤ 2*radius n
  · rw [shrink_near n x hx,zero_sub,norm_neg,shrink,norm_smul,Real.norm_eq_abs,
      max_eq_left (by linarith),abs_of_nonneg (by apply div_nonneg <;> linarith),
      div_mul_cancel₀ _ hyp.ne']
    linarith
  have hxp : 0 < ‖x‖ := by linarith
  let a := 2*radius n / ‖y‖
  let b := 2*radius n / ‖x‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_left (by positivity) hxp h
  have hb : b ≤ 1 := (div_le_one hxp).mpr (by linarith)
  have e : shrink n x - shrink n y = (1-a) • (x-y) - (b-a) • x := by
    rw [shrink_far n x (by linarith),shrink_far n y (by linarith)]
    unfold a b
    module
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  have ea : a * ‖y‖ = 2 * radius n := div_mul_cancel₀ _ hyp.ne'
  have eb : b * ‖x‖ = 2 * radius n := div_mul_cancel₀ _ hxp.ne'
  nlinarith [mul_le_mul_of_nonneg_left ht ha,norm_nonneg (x-y)]

def lane (π : Fin (n+1) ↪ Fin d) (x : Space d) := hardValue π x - tailCost n x
def slope (π : Fin (n+1) ↪ Fin d) (x : Space d) := hardGrad π x - cut n x

lemma lane_gradient (π : Fin (n+1) ↪ Fin d) (x : Space d) :
    HasGradientAt (lane π) (slope π x) x := by
  rw [hasGradientAt_iff_hasFDerivAt,slope,map_sub]
  exact (hardValue_hasGradientAt π x).hasFDerivAt.sub (tail_deriv n x).hasFDerivAt

lemma slope_lip (π : Fin (n+1) ↪ Fin d) (x y : Space d) :
    ‖slope π x - slope π y‖ ≤ 1025 * ‖x-y‖ := by
  have hr : 6 ≤ radius n := by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [slope,slope,sub_sub_sub_comm,cut,cut,← smul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by have := radius_pos n; positivity)]
  have ht : 2 / radius n ≤ 1/3 := by rw [div_le_div_iff₀ (radius_pos n) (by norm_num)]; linarith
  have hh := mul_le_mul ht (shrink_lip n x y) (norm_nonneg _) (by norm_num)
  linarith [hardGrad_lipschitz π x y]

lemma slope_far (π : Fin (n+1) ↪ Fin d) (x : Space d) (hx : 2*radius n ≤ ‖x‖) :
    ‖slope π x‖ = 4 := by
  have hr := radius_pos n
  have hp : 0 < ‖x‖ := by linarith
  rw [slope,hardGrad_outside π x hx,wallGrad,cut,shrink_far n x hx,← smul_sub,
    sub_sub_cancel,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos (by positivity)]
  field_simp
  ring

lemma slope_large (π : Fin (n+1) ↪ Fin d) (x : Space d)
    (h : ‖x‖ ≤ 2*radius n → |sel π x (Fin.last n)| ≤ 1/4) :
    1/20 ≤ ‖slope π x‖ := by
  rcases le_total ‖x‖ (2*radius n) with hx|hx
  · rw [slope,cut,shrink_near n x hx,smul_zero,sub_zero]
    exact hardGrad_lower π x (by linarith [h hx])
  · rw [slope_far π x hx]; norm_num

lemma slope_bound (π : Fin (n+1) ↪ Fin d) (x : Space d) :
    ‖slope π x‖ ≤ 27 * Real.sqrt (n+1) := by
  have hs := (sqrt_bounds n).1
  rcases le_total ‖x‖ (2*radius n) with hx|hx
  · rw [slope,cut,shrink_near n x hx,smul_zero,sub_zero,hardGrad]
    let t := weight (width n) (chain (sel π x)) (wallFn n x)
    have ht : 0 ≤ t := weight_nonneg _ _ _
    have ht' : t ≤ 1 := weight_le_one _ _ _
    have hw : ‖wallGrad n x‖ ≤ 4 := by
      rw [wallGrad_norm,div_le_iff₀ (radius_pos n)]; linarith
    apply (norm_add_le _ _).trans
    change ‖t • _‖ + ‖(1-t) • _‖ ≤ _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left ((adjoint_norm π _).trans (field_norm (sel π x))) ht,
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht')]
  · rw [slope_far π x hx]; linarith

lemma lane_gap (π : Fin (n+1) ↪ Fin d) (x : Space d) :
    lane π 0 - lane π x ≤ 3 * ((n : ℝ)+1) := by
  have hr := radius_pos n
  have ht : tailCost (d := d) n 0 = 0 := by
    simp [tailCost,excess,hr.le]
  rw [lane,lane,hardValue_zero,ht]
  rcases le_total ‖x‖ (2*radius n) with hx|hx
  · rw [tailCost,excess,max_eq_right (sub_nonpos.mpr hx)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,mul_zero]
    linarith [hardValue_lower π x]
  have hw : wallFn n x ≤ hardValue π x :=
    (le_max_right _ _).trans (smoothMax_ge _ _ _
      (width_pos n))
  have hc : tailCost n x ≤ wallFn n x := by
    rw [tailCost,excess,max_eq_left (by linarith),wallFn]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx hr.le]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end LongTails.Proofs.SampleAsync
