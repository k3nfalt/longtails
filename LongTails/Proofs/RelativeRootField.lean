import LongTails.Proofs.RelativeRootEmbedding

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeRootField

open RelativeRootEmbedding

noncomputable section

variable {d k : ℕ}

def height (π : Fin (k+2) ↪ Fin d) (x : E d) := ⟪axis π, x⟫

def offset (M h : ℝ) := h + 256 / M^2 * (M - h)

def factor (M h : ℝ) := min 1 (|h-M| / M)

def field (M δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d) :=
  x - offset M (height π x) • axis π - factor M (height π x) • forcing δ π x

lemma height_lip (π : Fin (k+2) ↪ Fin d) (x y : E d) :
    |height π x - height π y| ≤ ‖x-y‖ := by
  unfold height
  rw [← inner_sub_right]
  simpa only [axis_norm, one_mul] using abs_real_inner_le_norm (axis π) (x-y)

lemma root (M δ : ℝ) (π : Fin (k+2) ↪ Fin d) :
    field M δ π (M • axis π) = 0 := by
  have he : height π (M • axis π) = M := by
    simp [height, real_inner_smul_right, axis_norm]
  simp [field, he, offset, factor]

lemma factor_bounds {M : ℝ} (hm : 4096 ≤ M) (h : ℝ) :
    0 ≤ factor M h ∧ factor M h ≤ 1 := by
  have hp : 0 < M := by linarith
  exact ⟨le_min zero_le_one (by positivity), min_le_left ..⟩

lemma factor_lip {M : ℝ} (hm : 4096 ≤ M) (h g : ℝ) :
    |factor M h - factor M g| ≤ |h-g| := by
  have hp : 0 < M := by linarith
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  rw [← sub_div, abs_div, abs_of_pos hp]
  refine (div_le_self (abs_nonneg _) (show 1 ≤ M by linarith)).trans ?_
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (h-M) (g-M)

lemma offset_lip {M : ℝ} (hm : 4096 ≤ M) (h g : ℝ) :
    |offset M h - offset M g| ≤ |h-g| := by
  have hp : 0 < M := by linarith
  have hc : 256 / M^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [show offset M h - offset M g = (1 - 256 / M^2) * (h-g) by unfold offset; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hc)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))

lemma field_lip {M : ℝ} (hm : 4096 ≤ M) (δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x y : E d) :
    ‖field M δ π x - field M δ π y‖ ≤ 128 * ‖x-y‖ := by
  let h := height π x
  let g := height π y
  have hh : |h-g| ≤ ‖x-y‖ := height_lip π x y
  have hb := (offset_lip hm h g).trans hh
  have hf := (factor_lip hm h g).trans hh
  have he : field M δ π x - field M δ π y =
      (x-y) - (offset M h - offset M g) • axis π -
        factor M h • (forcing δ π x - forcing δ π y) -
        (factor M h - factor M g) • forcing δ π y := by
    unfold field
    dsimp [h, g]
    simp only [sub_smul, smul_sub]
    abel
  rw [he]
  refine (norm_sub_le ..).trans ?_
  refine (add_le_add_left (norm_sub_le ..) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le ..) _) _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    axis_norm, abs_of_nonneg (factor_bounds hm h).1]
  have hu := mul_le_mul (factor_bounds hm h).2 (forcing_lip δ π x y) (norm_nonneg _) zero_le_one
  have hv := mul_le_mul hf (forcing_norm δ π y) (norm_nonneg _) (norm_nonneg _)
  linarith [norm_nonneg (x-y)]

lemma energy {M : ℝ} (hm : 4096 ≤ M) (h u : ℝ) :
    (1 / M^2) * (u^2 + (h-M)^2) ≤ u^2 + 256 / M^2 * (h-M)^2 -
      factor M h * (13 * |u|) := by
  have hp : 0 < M := by linarith
  have hs : 1 / M^2 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hf : factor M h ≤ |h-M|/M := min_le_right ..
  have he : (|h-M|/M)^2 = 1/M^2 * (h-M)^2 := by
    rw [div_pow, sq_abs]
    ring
  have ha := sq_nonneg (|u| - 13 * (|h-M|/M))
  rw [sub_sq, sq_abs, mul_pow, he] at ha
  linarith [mul_le_mul_of_nonneg_right hf (show 0 ≤ 13 * |u| by positivity),
    mul_le_mul_of_nonneg_right hs (sq_nonneg u), sq_nonneg (|h-M|/M),
    show 256 / M^2 * (h-M)^2 = 256 * (1 / M^2 * (h-M)^2) by ring]

lemma field_qsm {M : ℝ} (hm : 4096 ≤ M) (δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d) :
    1 / M^2 * ‖x - M • axis π‖ ^ 2 ≤ ⟪field M δ π x, x - M • axis π⟫ := by
  let h := height π x
  let y := x - h • axis π
  have hy : ⟪axis π, y⟫ = 0 := by
    simp [y, h, height, inner_sub_right, real_inner_smul_right,
      axis_norm]
  have yh : ⟪y, axis π⟫ = 0 := by rw [real_inner_comm, hy]
  have hd : x - M • axis π = y + (h-M) • axis π := by
    unfold y
    rw [sub_smul]
    abel
  have he : field M δ π x =
      y + (256 / M^2 * (h-M)) • axis π - factor M h • forcing δ π x := by
    unfold field offset y h
    rw [add_smul, ← neg_sub (height π x) M, mul_neg, neg_smul]
    abel
  rw [hd, he, norm_add_sq_real, norm_smul, Real.norm_eq_abs, axis_norm, mul_one, sq_abs,
    real_inner_smul_right, yh]
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hy, yh, real_inner_self_eq_norm_sq, axis_norm,
    forcing_orthogonal, mul_zero, zero_add, add_zero, mul_one, one_pow]
  have hbound : ⟪forcing δ π x, y⟫ ≤ 13 * |‖y‖| := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (forcing_norm δ π x) (norm_nonneg _))
  linarith [energy hm h ‖y‖, mul_le_mul_of_nonneg_left hbound (factor_bounds hm h).1]

end

end LongTails.Proofs.RelativeRootField
