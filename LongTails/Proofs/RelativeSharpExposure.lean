import LongTails.Proofs.RelativeSharpInstance

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpExposure

open RelativeSharpFacet RelativeSharpChain RelativeSharpMargins RelativeSharpInstance SharpChainGeometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α β : ℝ} (T : Tuning α β) {u : ℕ → E} {D ε : ℝ} {k : ℕ} (F : Frame u k)
  (hD : 0 < D) (he : 0 < ε) (heD : 16 * ε ≤ D)
  (hk : 6 * ε ≤ gap (16 * β) D k)

noncomputable def tol (β ε D : ℝ) := ε * β ^ 3 / (16 * D)

include T hD he heD in
lemma tolerance : tol β ε D ≤ 1 / 16 := by
  unfold tol
  have hh : β ^ 3 ≤ 1 := pow_le_one₀ T.hβ.le (by linarith [T.hsmall, T.hα])
  rw [div_le_iff₀ (by positivity)]
  nlinarith

include T hD he hk in
lemma tiny {i : ℕ} (hi : i ≤ k) {x : E} (hx : ‖x‖ ≤ 8 * D)
    (hs : |⟪u i, x⟫| < tol β ε D * (D + ‖x‖)) :
    |⟪u i, x⟫| ≤ β ^ 3 * gap (16 * β) D i := by
  have hb := T.hβ
  have h : tol β ε D * (D + ‖x‖) ≤ tol β ε D * (16 * D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by unfold tol; positivity)
  unfold tol at h hs
  rw [div_mul_cancel₀ _ (by positivity)] at h
  rw [mul_comm (β ^ 3)]
  exact (hs.le.trans h).trans (mul_le_mul_of_nonneg_right
    (by linarith [gap_anti _ _ (small T) hD hi]) (by positivity))

include F hD in
lemma distant (x : E) (hx : 8 * D < ‖x‖) {i : ℕ} (hi : i < k)
    (hs : |⟪u i, x⟫| ≤ (1 / 16) * (D + ‖x‖)) :
    piece T u D k i x < ‖x‖ - 2 * D := by
  let t := target u (16 * β) D k
  let p := partialTarget u (16 * β) D i
  let r := gap (16 * β) D i
  have hr : 0 < r := gap_pos _ _ (small T) hD i
  have hr' : r ≤ D := by
    simpa [gap, r] using gap_anti _ _ (small T) hD (Nat.zero_le i)
  have ht : ‖t‖ = D := length T F hD
  have hp : ‖t - p‖ = r := tail F (small T) hD hi.le
  have h1 : ‖x - t‖ ≤ ‖x‖ + D := by linarith [norm_sub_le x t]
  have h2 : ‖perp (u i) (x - t)‖ ≤ ‖x - t‖ := by
    nlinarith [perp_sq (F.unit i hi.le) (x - t), sq_nonneg ⟪u i, x - t⟫, norm_nonneg (x - t)]
  have h3 : root (x - p) r ≤ ‖x‖ + 3 * D := by
    linarith [root_upper (x - p) hr, norm_sub_le_norm_sub_add_norm_sub x t p]
  have h4 : ⟪u i, x - t⟫ ≤ (1 / 16) * (D + ‖x‖) + D := by
    rw [inner_sub_right]
    have h := (abs_le.mp (abs_real_inner_le_norm (u i) t)).1
    rw [F.unit i hi.le, ht] at h
    linarith [(abs_le.mp hs).2]
  obtain ⟨ha, ha', hb, _⟩ := bounds T
  have hb' := T.hb
  have hβ := T.hβ
  change T.a * ‖perp (u i) (x - t)‖ + T.b * ⟪u i, x - t⟫ + 4 * β * (root (x - p) r - 2 * r) < _
  linarith [mul_le_mul (h2.trans h1) ha' ha (by positivity),
    mul_le_mul h4 hb (by linarith) (by positivity),
    mul_le_mul (show root (x - p) r - 2 * r ≤ ‖x‖ + 3 * D by linarith)
      (show 4 * β ≤ 1 / 16 by linarith [T.hsmall, T.hα]) (by positivity) (by positivity)]

include F hD he heD hk in
lemma exposed (x : E) {j : ℕ} (hj : j < k)
    (hs : ∀ i, j ≤ i → i ≤ k → |⟪u i, x⟫| < tol β ε D * (D + ‖x‖)) :
    active T u D k x = some none ∨
      ∃ i : Fin k, i.val ≤ j ∧ active T u D k x = some (some i) := by
  have hc : ‖x‖ - 2 * D ≤ obj T u D k x := dominates T u D k x (some none)
  have hv : piece T u D k j x ≤ obj T u D k x := dominates T u D k x (some (some ⟨j, hj⟩))
  have hn (hx : ‖x‖ ≤ 8 * D) (i : ℕ) (hi : j ≤ i) (hi' : i ≤ k) :=
    tiny T hD he hk hi' hx (hs i hi hi')
  unfold obj at hc hv
  cases ha : active T u D k x with
  | none =>
    rw [ha, val] at hc hv
    exfalso
    rcases le_or_gt ‖x‖ (8 * D) with hx|hx
    · apply (radial T F hD hj x _).not_ge hv
      have hh : β ^ 3 ≤ β := by nlinarith [mul_le_mul_of_nonneg_left (small T).le T.hβ.le, T.hβ]
      exact (hn hx j le_rfl hj.le).trans
        (mul_le_mul_of_nonneg_right hh (gap_pos _ _ (small T) hD _).le)
    · have hl := norm_sub_le x (target u (16 * β) D k)
      rw [length T F hD] at hl
      linarith [mul_le_mul T.hsmall hl (norm_nonneg _) (by norm_num)]
  | some a =>
    cases a with
    | none => exact Or.inl rfl
    | some i =>
      right
      refine ⟨i, ?_, rfl⟩
      by_contra! h
      rw [ha, val] at hc hv
      rcases le_or_gt ‖x‖ (8 * D) with hx|hx
      · have hd (l : ℕ) (hl : j ≤ l) (hl' : l + 1 < k) :
            piece T u D k (l + 1) x < piece T u D k l x :=
          ordering T F hD hl' x fun m hm hm' => hn hx m (hl.trans hm) hm'.le
        have hh (l : ℕ) (hl : j < l) (hl' : l < k) : piece T u D k l x < piece T u D k j x := by
          induction l, hl using Nat.le_induction with
          | base => exact hd j le_rfl hl'
          | succ l h ih => exact (hd l (by omega) hl').trans (ih (by omega))
        exact (hh _ h i.isLt).not_ge hv
      · exact (distant T F hD x hx i.isLt ((hs i h.le i.isLt.le).le.trans
          (mul_le_mul_of_nonneg_right (tolerance T hD he heD) (by positivity)))).not_ge hc

end LongTails.Proofs.RelativeSharpExposure
