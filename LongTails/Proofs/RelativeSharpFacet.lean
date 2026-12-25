import LongTails.Proofs.SharpChainLowerBound

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpFacet

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

def normal (x : E) := ‖x‖⁻¹ • x

lemma normal_norm (x : E) : ‖normal x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h, normal]
  simp [normal, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma normal_support (x y : E) : ‖x‖ + ⟪normal x, y - x⟫ ≤ ‖y‖ := by
  have h : ⟪normal x, x⟫ = ‖x‖ := by
    rw [normal, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
    by_cases h : x = 0
    · simp [h]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]
  rw [inner_sub_right, h]
  linarith [(abs_le.mp (abs_real_inner_le_norm (normal x) y)).2,
    mul_le_mul_of_nonneg_right (normal_norm x) (norm_nonneg y)]

def perp (u z : E) := z - ⟪u, z⟫ • u

lemma perp_sq {u : E} (hu : ‖u‖ = 1) (z : E) :
    ‖perp u z‖ ^ 2 = ‖z‖ ^ 2 - ⟪u, z⟫ ^ 2 := by
  rw [perp, norm_sub_sq_real, norm_smul, hu, real_inner_smul_right, real_inner_comm z,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma perp_orth {u : E} (hu : ‖u‖ = 1) (z : E) : ⟪normal (perp u z), u⟫ = 0 := by
  rw [normal, real_inner_smul_left]
  simp [perp, inner_sub_left, real_inner_smul_left, hu,
    real_inner_comm z u]

def root (p : E) (D : ℝ) := Real.sqrt (‖p‖ ^ 2 + D ^ 2)

omit [InnerProductSpace ℝ E] in
lemma root_sq (p : E) (D : ℝ) : root p D ^ 2 = ‖p‖ ^ 2 + D ^ 2 :=
  Real.sq_sqrt (by positivity)

def shift (p : E) (D : ℝ) := (root p D)⁻¹ • p

lemma shift_norm (p : E) {D : ℝ} (hD : 0 < D) : ‖shift p D‖ ≤ 1 := by
  have hr : 0 < root p D := by unfold root; positivity
  rw [shift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ hr, mul_one]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma shift_support (p y : E) {D : ℝ} (hD : 0 < D) :
    root p D + ⟪shift p D, y - p⟫ ≤ root y D := by
  rw [shift, real_inner_smul_left, inv_mul_eq_div]
  exact SharpChainGeometry.sqrt_norm_lower p y D (by positivity)

structure Tuning (α β : ℝ) where
  a : ℝ
  b : ℝ
  ha : a = α * (1 - 8 * β)
  hb : 3 / 4 ≤ b
  hsq : b ^ 2 + a ^ 2 = (1 - 4 * β) ^ 2
  hα : 0 ≤ α
  hβ : 0 < β
  hsmall : α + β ≤ 1 / 64

variable {α β : ℝ} (T : Tuning α β)

def tune (hα : 0 ≤ α) (hβ : 0 < β) (hs : α + β ≤ 1 / 64) : Tuning α β where
  hα := hα
  hβ := hβ
  hsmall := hs
  a := α * (1 - 8 * β)
  b := Real.sqrt ((1 - 4 * β) ^ 2 - (α * (1 - 8 * β)) ^ 2)
  ha := rfl
  hb := by
    apply Real.le_sqrt_of_sq_le
    have h := mul_nonneg hα (show 0 ≤ 1 - 8 * β by linarith)
    have h' : α * (1 - 8 * β) ≤ 1 / 64 := by nlinarith
    nlinarith [sq_le_sq' (by linarith : -(1 / 64) ≤ α * (1 - 8 * β)) h']
  hsq := by
    rw [Real.sq_sqrt, sub_add_cancel]
    have h := mul_nonneg hα (show 0 ≤ 1 - 8 * β by linarith)
    nlinarith [sq_le_sq' (show -(1 - 4 * β) ≤ α * (1 - 8 * β) by linarith)
      (show α * (1 - 8 * β) ≤ 1 - 4 * β by nlinarith)]

lemma bounds : 0 ≤ T.a ∧ T.a ≤ 1 / 64 ∧ T.b ≤ 1 ∧ α + β ≤ T.a + 4 * β := by
  have hsmall := T.hsmall
  have hβ := T.hβ
  have hα := T.hα
  have hs := T.hsq
  rw [T.ha]
  refine ⟨mul_nonneg T.hα (by linarith), ?_, ?_, ?_⟩ <;>
    nlinarith [T.hα, T.hβ, T.hsmall, sq_nonneg T.a]

def value (u t p : E) (D : ℝ) (x : E) :=
  T.a * ‖perp u (x - t)‖ + T.b * ⟪u, x - t⟫ + 4 * β * (root (x - p) D - 2 * D)

def report (u p : E) (D : ℝ) (x : E) :=
  T.b • u + (4 * β) • shift (x - p) D

def slope (u t p : E) (D : ℝ) (x : E) :=
  report T u p D x + T.a • normal (perp u (x - t))

lemma support {u : E} (hu : ‖u‖ = 1) (t p : E) {D : ℝ} (hD : 0 < D) (x y : E) :
    value T u t p D x + ⟪slope T u t p D x, y - x⟫ ≤ value T u t p D y := by
  have h := normal_support (perp u (x - t)) (perp u (y - t))
  have he : perp u (y - t) - perp u (x - t) =
      y - x - (⟪u, y - t⟫ - ⟪u, x - t⟫) • u := by unfold perp; rw [sub_smul]; abel
  rw [he, inner_sub_right, real_inner_smul_right, perp_orth hu, mul_zero, sub_zero] at h
  have h' := shift_support (x - p) (y - p) hD
  rw [sub_sub_sub_cancel_right] at h'
  have hv : ⟪u, y - x⟫ = ⟪u, y - t⟫ - ⟪u, x - t⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  simp only [value, slope, report, inner_add_left, real_inner_smul_left, hv]
  linarith [mul_le_mul_of_nonneg_left h (bounds T).1,
    mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * β by linarith [T.hβ])]

lemma precision {u : E} (hu : ‖u‖ = 1) (t p : E) {D : ℝ} (hD : 0 < D) (x : E) :
    ‖slope T u t p D x‖ ≤ 1 ∧
    ‖report T u p D x - slope T u t p D x‖ ≤ α * ‖slope T u t p D x‖ := by
  set w := perp u (x - t)
  set v := (4 * β) • shift (x - p) D
  set g := T.a • normal w + T.b • u
  have hv : ‖v‖ ≤ 4 * β := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [T.hβ])]
    exact mul_le_of_le_one_right (by linarith [T.hβ]) (shift_norm _ hD)
  have he : slope T u t p D x = g + v := by unfold slope report g v w; abel
  have hg : ‖g‖ ^ 2 = T.a ^ 2 * ‖normal w‖ ^ 2 + T.b ^ 2 := by
    have ho : ⟪normal w, u⟫ = 0 := perp_orth hu _
    unfold g
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul,
      norm_smul, hu, mul_pow, Real.norm_eq_abs, sq_abs, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have h1 : 0 < 1 - 4 * β := by linarith [T.hα, T.hsmall]
  constructor
  · rw [he]
    have h : ‖g‖ ≤ 1 - 4 * β := by
      apply le_of_sq_le_sq _ h1.le
      rw [hg, ← T.hsq]
      have hh : ‖normal w‖ ^ 2 ≤ 1 := by nlinarith [normal_norm w, norm_nonneg (normal w)]
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg T.a)]
    linarith [norm_add_le g v]
  · rw [slope, show perp u (x - t) = w from rfl, sub_add_cancel_left, norm_neg]
    by_cases hw : w = 0
    · simp only [hw, normal, norm_zero, inv_zero, smul_zero]
      exact mul_nonneg T.hα (norm_nonneg _)
    have hn : ‖normal w‖ = 1 := by
      simp [normal, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have h : ‖g‖ = 1 - 4 * β := by
      rw [hn, one_pow, mul_one] at hg
      nlinarith [T.hsq, norm_nonneg g]
    have hh : 1 - 8 * β ≤ ‖g + v‖ := by
      have hl := norm_sub_le (g + v) v
      rw [add_sub_cancel_right] at hl
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bounds T).1, hn, mul_one]
    change T.a ≤ α * ‖slope T u t p D x‖
    rw [he, T.ha]
    exact mul_le_mul_of_nonneg_left hh T.hα

end

end LongTails.Proofs.RelativeSharpFacet
