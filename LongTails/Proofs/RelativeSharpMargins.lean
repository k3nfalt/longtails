import LongTails.Proofs.RelativeSharpChain

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpMargins

open RelativeSharpFacet SharpChainGeometry RelativeSharpChain

variable {α β : ℝ} (T : Tuning α β) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ℕ → E} {k : ℕ} (F : Frame u k) {D : ℝ}

include T in
lemma small : (16 * β) ^ 2 < 1 := by
  nlinarith [T.hsmall, T.hα, T.hβ]

omit [InnerProductSpace ℝ E] in
lemma root_lower (p : E) {r : ℝ} (_hr : 0 < r) :
    ‖p‖ ≤ root p r ∧ r ≤ root p r := by
  constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith

omit [InnerProductSpace ℝ E] in
lemma root_upper (p : E) {r : ℝ} (hr : 0 < r) : root p r ≤ ‖p‖ + r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [root_sq]
  nlinarith [norm_nonneg p]

noncomputable def piece (u : ℕ → E) (D : ℝ) (k i : ℕ) (x : E) :=
  value T (u i) (target u (16 * β) D k) (partialTarget u (16 * β) D i) (gap (16 * β) D i) x

include F in
lemma radial (hD : 0 < D) {i : ℕ} (hi : i < k) (x : E)
    (hx : |⟪u i, x⟫| ≤ β * gap (16 * β) D i) :
    (α + β) * ‖x - target u (16 * β) D k‖ < piece T u D k i x := by
  let t := target u (16 * β) D k
  let p := partialTarget u (16 * β) D i
  let r := gap (16 * β) D i
  have hr : 0 < r := gap_pos _ _ (small T) hD _
  have hb := T.hβ
  have hz : 15 * (β * r) ≤ ⟪u i, x - t⟫ := by
    unfold t
    rw [coordinate F _ _ _ hi]
    unfold r
    linarith [(abs_le.mp hx).1]
  have hnorm : ‖x - t‖ ≤ ‖perp (u i) (x - t)‖ + ⟪u i, x - t⟫ := by
    have h := norm_sub_le (perp (u i) (x - t)) (-(⟪u i, x - t⟫ • u i))
    rw [sub_neg_eq_add, perp, sub_add_cancel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith), F.unit i hi.le, mul_one] at h
    exact h
  have ht : ‖t - p‖ = r := tail F (small T) hD hi.le
  have ht' : ‖x - t‖ ≤ root (x - p) r + r := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x p t, (root_lower (x - p) hr).1,
      norm_sub_rev t p]
  obtain ⟨ha, ha', _, hs⟩ := bounds T
  change _ < T.a * ‖perp (u i) (x - t)‖ + T.b * ⟪u i, x - t⟫ + 4 * β * (root (x - p) r - 2 * r)
  change (α + β) * ‖x - t‖ < _
  have hba' : 7 / 10 ≤ T.b - T.a := by linarith [T.hb]
  have hgain : (α + β) * ‖x - t‖ ≤ (T.a + 3 * β) * ‖x - t‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [T.ha]
    nlinarith [T.hsmall, T.hα]
  nlinarith only [hgain, mul_le_mul_of_nonneg_left hnorm ha,
    mul_le_mul_of_nonneg_left ht' hb.le, mul_le_mul_of_nonneg_left (root_lower (x - p) hr).2 hb.le,
    mul_le_mul_of_nonneg_right hba' (show 0 ≤ ⟪u i, x - t⟫ by nlinarith),
    hz, mul_pos hb hr]

include F T in
lemma root_step (hD : 0 < D) {i : ℕ} (hi : i < k) (x : E) :
    root (x - partialTarget u (16 * β) D (i + 1)) (gap (16 * β) D (i + 1)) ≤
      root (x - partialTarget u (16 * β) D i) (gap (16 * β) D i) + |⟪u i, x⟫| := by
  have hq : (16 * β) ^ 2 < 1 := small T
  have hq' : 16 * β ≤ 1 := by nlinarith
  have hr := gap_pos _ _ hq hD i
  have hr' := (root_lower (x - partialTarget u (16 * β) D i) hr).2
  apply le_of_sq_le_sq _ (by linarith [abs_nonneg ⟪u i, x⟫])
  rw [add_sq, root_sq, root_sq, partialTarget, sub_sub_eq_add_sub, add_sub_right_comm,
    norm_add_sq_real, real_inner_smul_right, real_inner_comm (u i), inner_sub_right,
    before F _ _ le_rfl hi.le, sub_zero, norm_smul, F.unit i hi.le, mul_one, Real.norm_eq_abs, sq_abs,
    gap_succ_sq _ _ hq]
  have hβ := T.hβ
  have he := mul_le_mul_of_nonneg_left (le_abs_self ⟪u i, x⟫)
    (show 0 ≤ 16 * β * gap (16 * β) D i by positivity)
  have h' := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hr.le hq').trans hr') (abs_nonneg ⟪u i, x⟫)
  nlinarith only [he, h', sq_nonneg |⟪u i, x⟫|]

include T in
lemma drop_bound {r s : ℝ} (hr : 0 < r) (_hs : 0 < s)
    (he : s ^ 2 = (1 - (16 * β) ^ 2) * r ^ 2) : 128 * β ^ 2 * r ≤ r - s := by
  have hn : (16 * β) ^ 2 ≤ 1 := (small T).le
  have hp : 0 ≤ r - 128 * β ^ 2 * r := by nlinarith [mul_le_mul_of_nonneg_right hn hr.le]
  have h : s ≤ r - 128 * β ^ 2 * r := by
    apply le_of_sq_le_sq _ hp
    nlinarith only [he, sq_nonneg (128 * β ^ 2 * r)]
  linarith

lemma separate {r s a b m n l w : ℝ} (hr : 0 < r) (hs : 0 < s)
    (he : s ^ 2 = (1 - (16 * β) ^ 2) * r ^ 2)
    (ha : |a - 16 * β * r| ≤ β ^ 3 * r) (hb : |b - 16 * β * s| ≤ β ^ 3 * s)
    (hm : b ≤ a → 0 ≤ b → n - m ≤ a - b)
    (hw : w ≤ l + β ^ 3 * r) :
    T.a * n + T.b * b + 4 * β * (w - 2 * s) < T.a * m + T.b * a + 4 * β * (l - 2 * r) := by
  have hp := T.hβ
  have h1 := drop_bound T hr hs he
  have hd : 128 * β ^ 3 * r ≤ β * (r - s) := by nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  have hsr : s ≤ r := by nlinarith
  have hz : 0 ≤ b := by
    have ht : β ^ 3 ≤ 16 * β := by nlinarith [mul_le_mul_of_nonneg_left (small T).le hp.le]
    linarith [(abs_le.mp hb).1, mul_le_mul_of_nonneg_right ht hs.le]
  have hgap : 15 * (β * (r - s)) ≤ a - b := by
    linarith [show 0 < β ^ 3 * r by positivity, (abs_le.mp ha).1, (abs_le.mp hb).2,
      mul_le_mul_of_nonneg_left hsr (pow_nonneg hp.le 3)]
  have hba : b ≤ a := by nlinarith
  have hcost := mul_le_mul_of_nonneg_left (hm hba hz) (bounds T).1
  have ht : 7 / 10 ≤ T.b - T.a := by linarith [T.hb, (bounds T).2.1]
  have hw' := mul_le_mul_of_nonneg_left hw hp.le
  have hh : β * (β ^ 3 * r) ≤ β ^ 3 * r :=
    mul_le_of_le_one_left (by positivity) (by linarith [T.hsmall, T.hα])
  linarith only [hcost, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hba), hgap, hd, hw', hh,
    show 0 < β ^ 3 * r by positivity]

include F in
lemma ordering (hD : 0 < D) {i : ℕ} (hi : i + 1 < k) (x : E)
    (hx : ∀ j, i ≤ j → j < k → |⟪u j, x⟫| ≤ β ^ 3 * gap (16 * β) D j) :
    piece T u D k (i + 1) x < piece T u D k i x := by
  exact separate T (gap_pos _ _ (small T) hD i) (gap_pos _ _ (small T) hD (i + 1))
    (gap_succ_sq _ _ (small T) i)
    (by rw [coordinate F _ _ _ (show i < k by omega), add_sub_cancel_right]; exact hx i le_rfl (by omega))
    (by rw [coordinate F _ _ _ hi, add_sub_cancel_right]; exact hx _ (by omega) hi)
    (perp_compare (F.unit i (by omega)) (F.unit _ hi.le) (F.orth _ _ (by omega) hi.le))
    ((root_step T F hD (show i < k by omega) x).trans
      (add_le_add le_rfl (hx i le_rfl (by omega))))

end LongTails.Proofs.RelativeSharpMargins
