import LongTails.Algorithms.TimedErrorFeedback
import LongTails.Proofs.LinearDecaySgdStep

open OracleTemplate
open LongTails.Algorithms.TimedErrorFeedback
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def potential (L : ℝ) (f : E → ℝ) (u : E) (s : Momentum E) (e : E) : ℝ :=
  L * mass s.k * (f s.x - f u) + 2 * L ^ 2 * ‖s.z - u‖ ^ 2 -
    s.k * L * ⟪e, s.z - u⟫

lemma mass_succ (k : ℕ) : mass (k + 1) = mass k + ((k : ℝ) + 1) := by
  simp only [mass, Nat.cast_add, Nat.cast_one]
  ring

lemma mass_nonneg (k : ℕ) : 0 ≤ mass k := by unfold mass; positivity

lemma mass_pos (k : ℕ) : 0 < mass (k + 1) := by unfold mass; positivity

lemma weight_sq (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ 2 * mass (k + 1) := by
  simp only [mass, Nat.cast_add, Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) k]

noncomputable def gap (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  f x - f y - ⟪g y, x - y⟫

noncomputable def charge (L : ℝ) (f : E → ℝ) (g : E → E) (s t : Momentum E) :=
  L * mass s.k * gap f g s.x (center s) + L ^ 2 * ‖s.z - t.z‖ ^ 2 / 2

lemma coupling [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (s : Momentum E) (u h : E) :
    let t := advance L s h
    mass t.k * (f t.x - f u) + mass s.k * gap f g s.x (center s) ≤ mass s.k * (f s.x - f u) +
      ((s.k : ℝ) + 1) * ⟪g (center s), t.z - u⟫ + L * ‖t.z - s.z‖ ^ 2 := by
  let t := advance L s h
  let y := center s
  let a := (s.k : ℝ) + 1
  let A := mass (s.k + 1)
  have hA : 0 < A := mass_pos _
  have ha : 0 < a := by unfold a; positivity
  have hw : A = mass s.k + a := mass_succ _
  have hy : A • y = mass s.k • s.x + a • s.z := by
    exact smul_inv_smul₀ hA.ne' _
  have he : mass s.k • (s.x - y) + a • (u - y) + a • (s.z - u) = 0 := by
    rw [hw, add_smul] at hy
    calc
      _ = (mass s.k • s.x + a • s.z) - (mass s.k • y + a • y) := by module
      _ = 0 := sub_eq_zero.mpr hy.symm
  have h0 := congrArg (fun w => ⟪g y, w⟫) he
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h0
  have h2 := mul_le_mul_of_nonneg_left (Gradient.convex_support hc hg y u) ha.le
  have h3 : t.x - y = (a / A) • (t.z - s.z) := add_sub_cancel_left _ _
  have h4 := Gradient.smooth_upper_bound hg hl y t.x
  rw [h3, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a / A)] at h4
  have hr : A * (a / A) = a := mul_div_cancel₀ _ hA.ne'
  have hs : A * (a / A) ^ 2 ≤ 2 := by
    rw [div_pow, show A * (a ^ 2 / A ^ 2) = a ^ 2 / A by field_simp]
    exact (div_le_iff₀ hA).mpr (weight_sq _)
  have h5 : A * f t.x ≤ A * f y + a * ⟪g y, t.z - s.z⟫ + L * ‖t.z - s.z‖ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left h4 hA.le
    rw [mul_add, mul_add, ← mul_assoc A (a / A), hr, mul_pow] at hh
    linarith only [hh, mul_le_mul_of_nonneg_right hs
      (show 0 ≤ L * ‖t.z - s.z‖ ^ 2 by positivity)]
  change A * (f t.x - f u) + mass s.k * (f s.x - f y - ⟪g y, s.x - y⟫) ≤ mass s.k * (f s.x - f u) +
    a * ⟪g y, t.z - u⟫ + L * ‖t.z - s.z‖ ^ 2
  rw [show t.z - u = t.z - s.z + (s.z - u) by abel, inner_add_right, hw]
  rw [hw] at h5
  linarith only [h0, h2, h5]

lemma momentum_step [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (s : Momentum E) (u e b : E) :
    potential L f u (advance L s (g (center s) + e - b)) b +
        charge L f g s (advance L s (g (center s) + e - b)) ≤
      potential L f u s e + ((s.k : ℝ) + 1) ^ 2 * ‖e‖ ^ 2 + L * ‖e‖ * ‖s.z - u‖ := by
  let h := g (center s) + e - b
  let t := advance L s h
  let a := (s.k : ℝ) + 1
  have ha : 0 ≤ a := by unfold a; positivity
  have hd : (4 * L) • (s.z - t.z) = a • h := by
    change (4 * L) • (s.z - (s.z - (a / (4 * L)) • h)) = _
    rw [sub_sub_cancel, smul_smul, mul_div_cancel₀ _ (by positivity : 4 * L ≠ 0)]
  have hi := congrArg (fun w => ⟪w, t.z - u⟫) hd
  simp only [real_inner_smul_left, h, inner_sub_left, inner_add_left] at hi
  have he : ‖s.z - u‖ ^ 2 =
      ‖s.z - t.z‖ ^ 2 + 2 * ⟪s.z - t.z, t.z - u⟫ + ‖t.z - u‖ ^ 2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have hi' : 4 * L * ⟪s.z - t.z, t.z - u⟫ =
      a * (⟪g (center s), t.z - u⟫ + ⟪e, t.z - u⟫ - ⟪b, t.z - u⟫) := by
    rw [inner_sub_left]
    exact hi
  have hj : ⟪e, t.z - u⟫ = ⟪e, s.z - u⟫ - ⟪e, s.z - t.z⟫ := by
    simp only [inner_sub_right]
    ring
  have hk := mul_le_mul_of_nonneg_left (real_inner_le_norm e (s.z - t.z))
    (mul_nonneg ha hL.le)
  have hn := mul_le_mul_of_nonneg_left (neg_le_abs _ |>.trans
    (abs_real_inner_le_norm e (s.z - u))) hL.le
  have hs : mass t.k * (f t.x - f u) + mass s.k * gap f g s.x (center s) ≤
      mass s.k * (f s.x - f u) +
      a * ⟪g (center s), t.z - u⟫ + L * ‖t.z - s.z‖ ^ 2 :=
    coupling hL hc hg hl s u h
  rw [norm_sub_rev t.z s.z] at hs
  change potential L f u t b + charge L f g s t ≤ _
  unfold charge
  unfold potential
  rw [show (t.k : ℝ) = a by change ((s.k + 1 : ℕ) : ℝ) = a; push_cast; rfl]
  have hw : (s.k : ℝ) = a - 1 := by unfold a; ring
  have hse := mul_le_mul_of_nonneg_left hs hL.le
  rw [hw]
  linarith only [hse,
    congrArg (fun x => L * x) hi', congrArg (fun x => 2 * L ^ 2 * x) he,
    congrArg (fun x => a * L * x) hj, hn, hk, sq_nonneg (a * ‖e‖ - L * ‖s.z - t.z‖),
    sq_nonneg (a * ‖e‖)]

end LongTails.Proofs.TimedFeedback
