import LongTails.Proofs.BrightnessNativeInitialization
import LongTails.Proofs.BrightnessRotationRawDynamics

open scoped RealInnerProductSpace
open OracleTemplate

namespace LongTails.Proofs.FrozenReadoutCoordinates

open LongTails.Setups
open BrightnessFrozenReadout
open TwoSampleQuadraticPerceptron (Features shift direction margin)
open ManySampleConvolutionalPerceptron (Space axis)
open ManySampleConvolutionalPerceptronGeometry (axis_inner shift_axis axis_shift_inner)
open TwoSampleQuadraticPerceptronEmbedding (shift_add shift_smul)
open BrightnessScaledTwoTap (amplify centered start)
open BrightnessScaledCoordinates (centered_orthogonal)

noncomputable def pack (d : ℕ) : ℝ × Features d →ₗ[ℝ] Features d where
  toFun w := w.1 • axis d + w.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r w := by simp [smul_add, smul_smul]

noncomputable def physical (X : Cohort) (s : Space X.d) (R : ℝ) (w : ℝ × Features X.d) :
    Space X.d := ((start (X.joint s R)).1,(Real.sqrt R * gain s)⁻¹ • pack X.d w)

lemma taps (X : Cohort) (s : Space X.d) (R : ℝ) :
    (start (X.joint s R)).1 = (Real.sqrt R*s.1.1, Real.sqrt R*s.1.2) := by
  apply Prod.ext <;> dsimp [start,Cohort.joint] <;>
    field_simp <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> ring

lemma physical_start (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b : ℝ) :
    physical X s R (coordinates X s R K b).input.start = start (X.joint s R) := by
  apply Prod.ext
  · rfl
  change _ • ((gain s * ⟪axis X.d,s.2⟫ / R) • axis X.d + gain s • centered s.2) =
    (Real.sqrt R)⁻¹ • (centered s.2 + (⟪axis X.d,s.2⟫ / R) • axis X.d)
  rw [add_comm (centered s.2)]
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp
  · rw [mul_inv_rev, mul_comm (gain s)⁻¹, mul_assoc, inv_mul_cancel₀ hg, mul_one]

lemma filtered_axis (X : Cohort) (s : Space X.d) (i : Fin X.n) :
    ⟪axis X.d, filtered X s i⟫ = 0 := by
  have hz := centered_orthogonal X.d.property (X.x i)
  simp only [filtered, inner_add_right, real_inner_smul_right, axis_shift_inner, Cohort.z]
  erw [hz]
  ring

lemma row (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (i : Fin X.n) :
    let θ := start (X.joint s R)
    let x := amplify R (X.x i)
    θ.1.1 • x + θ.1.2 • shift x =
      (Real.sqrt R * gain s) • pack X.d (R * X.dc i, filtered X s i) := by
  dsimp only
  rw [taps]
  dsimp only [amplify,pack,LinearMap.coe_mk,AddHom.coe_mk,filtered]
  simp only [shift_add,shift_smul,shift_axis,smul_add,smul_smul]
  have cancel (a : ℝ) : Real.sqrt R * gain s * ((gain s)⁻¹ * a) = Real.sqrt R * a := by
    field_simp
  rw [cancel,cancel]
  dsimp only [Cohort.dc,Cohort.z,gain]
  module

lemma score_eq (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b : ℝ) (w : ℝ × Features X.d) (hw : ⟪axis X.d,w.2⟫ = 0) (i : Fin X.n) :
    margin .conv X.d (amplify R (X.x i)) (physical X s R w) =
      score (coordinates X s R K b).rows w i := by
  let x := amplify R (X.x i)
  let θ := physical X s R w
  have hid : margin .conv X.d x θ = ⟪θ.1.1 • x + θ.1.2 • shift x, θ.2⟫ := by
    simp [margin,inner_add_left,real_inner_smul_left]
  rw [hid]
  change ⟪(start (X.joint s R)).1.1 • x + (start (X.joint s R)).1.2 • shift x,_⟫ = _
  rw [row X s hg i]
  change ⟪(Real.sqrt R * gain s) • _,(Real.sqrt R * gain s)⁻¹ • _⟫ = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (Real.sqrt_pos.mpr hR).ne' hg),one_mul]
  change ⟪(R*X.dc i) • axis X.d + filtered X s i,w.1 • axis X.d + w.2⟫ =
    (R*X.dc i)*w.1 + ⟪w.2,filtered X s i⟫
  have hz := (real_inner_comm (axis X.d) (filtered X s i)).trans (filtered_axis X s i)
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hw,hz,mul_zero,add_zero,zero_add]
  erw [axis_inner X.d.property]
  rw [real_inner_comm w.2 (filtered X s i)]
  ring


lemma packed_force {u : Input} (rows : Rows u) (w : ℝ × Features u.d) :
    pack u.d (answer rows w).1 = (u.n : ℝ)⁻¹ • ∑ i,
      vote (score rows w i) • pack u.d (rows.dc i,rows.detail i) := by
  classical
  change ((u.n : ℝ)⁻¹ * ∑ i, rows.dc i * vote (score rows w i)) • axis u.d +
    (u.n : ℝ)⁻¹ • ∑ i, vote (score rows w i) • rows.detail i = _
  rw [mul_smul, ← smul_add, Finset.sum_smul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = vote (score rows w i) • (rows.dc i • axis u.d + rows.detail i)
  rw [smul_add,smul_smul,mul_comm]

lemma physical_force (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b : ℝ) (w : ℝ × Features X.d) (hw : ⟪axis X.d,w.2⟫ = 0) :
    (BrightnessScaledTwoTap.answer (X.joint s R) X.x (physical X s R w)).descent.2 =
      (Real.sqrt R * gain s) • pack X.d (answer (coordinates X s R K b).rows w).1 := by
  classical
  rw [packed_force (coordinates X s R K b).rows w,smul_comm,Finset.smul_sum]
  simp only [BrightnessScaledTwoTap.answer,Prod.smul_snd,Prod.snd_sum]
  apply congrArg ((X.n : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [score_eq X s hg hR K b w hw i]
  change Real.sigmoid _ • ((start (X.joint s R)).1.1 • _ + (start (X.joint s R)).1.2 • _) = _
  rw [row X s hg i,smul_comm (Real.sqrt R * gain s)]
  simp only [Real.sigmoid_def,neg_neg,vote,one_div]
  rfl

lemma iterate_centered (X : Cohort) (s : Space X.d) (R : ℝ) (K : ℕ) (b η : ℝ) (k : ℕ) :
    ⟪axis X.d,(BrightnessRotationRawDynamics.iterate (coordinates X s R K b) η k).2⟫ = 0 := by
  let p := coordinates X s R K b
  induction k with
  | zero =>
    change ⟪axis X.d,gain s • centered s.2⟫ = 0
    rw [real_inner_smul_right]
    erw [centered_orthogonal X.d.property]
    ring
  | succ k ih =>
    rw [BrightnessRotationRawDynamics.next]
    simp only [Prod.snd_add,Prod.smul_snd,inner_add_right,real_inner_smul_right,ih,zero_add]
    change η * ⟪axis X.d,(X.n : ℝ)⁻¹ • ∑ i,
      vote (score p.rows (BrightnessRotationRawDynamics.iterate p η k) i) • filtered X s i⟫ = 0
    simp only [real_inner_smul_right,inner_sum,filtered_axis,mul_zero,Finset.sum_const_zero]

lemma physical_step (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b η : ℝ) (k : ℕ) :
    let c := Real.sqrt R * gain s
    let p := coordinates X s R K b
    let w := fun j => physical X s R (BrightnessRotationRawDynamics.iterate p (η*c^2) j)
    w (k+1) = ((w k).1,(w k).2 + η •
      (BrightnessScaledTwoTap.answer (X.joint s R) X.x (w k)).descent.2) := by
  dsimp only
  rw [physical_force X s hg hR K b _ (iterate_centered ..), BrightnessRotationRawDynamics.next]
  apply Prod.ext
  · rfl
  change _ • (pack X.d (_ + _ • _)) = _ • pack X.d _ + _ • (_ • pack X.d _)
  simp only [map_add,map_smul,smul_add,smul_smul]
  congr 2
  field_simp [hg, (Real.sqrt_pos.mpr hR).ne']

end LongTails.Proofs.FrozenReadoutCoordinates
