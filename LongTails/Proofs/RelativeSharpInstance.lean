import LongTails.Proofs.RelativeSharpMargins

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpInstance

open RelativeSharpFacet RelativeSharpChain RelativeSharpMargins SharpChainGeometry

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α β : ℝ} (T : Tuning α β) (u : ℕ → E) (D : ℝ) (k : ℕ)

abbrev Face (k : ℕ) := Option (Option (Fin k))

def val (x : E) : Face k → ℝ
  | none => (α + β) * ‖x - target u (16 * β) D k‖
  | some none => ‖x‖ - 2 * D
  | some (some i) => piece T u D k i x

def grad (x : E) : Face k → E
  | none => (α + β) • normal (x - target u (16 * β) D k)
  | some none => normal x
  | some (some i) => slope T (u i) (target u (16 * β) D k)
      (partialTarget u (16 * β) D i) (gap (16 * β) D i) x

def reply (x : E) : Face k → E
  | none => (α + β) • normal (x - target u (16 * β) D k)
  | some none => normal x
  | some (some i) => report T (u i) (partialTarget u (16 * β) D i) (gap (16 * β) D i) x

def active (x : E) : Face k :=
  (Finset.exists_max_image Finset.univ (val T u D k x) Finset.univ_nonempty).choose

def obj (x : E) := val T u D k x (active T u D k x)
def oracle (x : E) := reply T u D k x (active T u D k x)
def subgrad (x : E) := grad T u D k x (active T u D k x)

lemma dominates (x : E) (j : Face k) : val T u D k x j ≤ obj T u D k x :=
  (Finset.exists_max_image Finset.univ (val T u D k x) Finset.univ_nonempty).choose_spec.2 j
    (Finset.mem_univ j)

lemma growth (x : E) : (α + β) * ‖x - target u (16 * β) D k‖ ≤ obj T u D k x :=
  dominates T u D k x none

variable {u D k} (F : Frame u k) (hD : 0 < D)

include F hD

include T in
lemma length : ‖target u (16 * β) D k‖ = D := by
  simpa [partialTarget, gap] using tail F (small T) hD (Nat.zero_le k)

lemma minimum : obj T u D k (target u (16 * β) D k) = 0 := by
  let t := target u (16 * β) D k
  apply le_antisymm _ (by simpa [t] using growth T u D k t)
  unfold obj
  generalize active T u D k (target u (16 * β) D k) = j
  rcases j with _|(_|i)
  · simp [val]
  · rw [val, length T F hD]; linarith
  · have hr := gap_pos _ _ (small T) hD i.val
    have hr' := root_upper (t - partialTarget u (16 * β) D i) hr
    rw [show ‖t - partialTarget u (16 * β) D i‖ = _ from tail F (small T) hD i.isLt.le] at hr'
    change value T (u i) t (partialTarget u (16 * β) D i) (gap (16 * β) D i) t ≤ 0
    simp only [value, sub_self, perp, inner_zero_right, zero_smul, norm_zero, mul_zero, add_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [T.hβ]) (by linarith)

lemma valid (x : E) : ‖subgrad T u D k x‖ ≤ 1 ∧
    ‖oracle T u D k x - subgrad T u D k x‖ ≤ α * ‖subgrad T u D k x‖ ∧
    ∀ y, obj T u D k x + ⟪subgrad T u D k x, y - x⟫ ≤ obj T u D k y := by
  unfold subgrad oracle
  unfold obj
  generalize hx : active T u D k x = j
  have hα := T.hα
  have hβ := T.hβ
  have hh : 0 ≤ α + β := by positivity
  rcases j with _|(_|i)
  · simp only [grad, reply, val, sub_self, norm_zero]
    refine ⟨?_, mul_nonneg hα (norm_nonneg _), fun y => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      exact (mul_le_of_le_one_right hh (normal_norm _)).trans (by linarith [T.hsmall])
    · apply le_trans _ (growth T u D k y)
      rw [real_inner_smul_left, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hh
      simpa only [sub_sub_sub_cancel_right] using
        normal_support (x - target u (16 * β) D k) (y - target u (16 * β) D k)
  · refine ⟨normal_norm x, ?_, fun y => ?_⟩
    · simp only [reply, grad, sub_self, norm_zero]
      exact mul_nonneg hα (norm_nonneg _)
    · apply le_trans _ (dominates T u D k y (some none))
      simp only [val, grad]
      linarith [normal_support x y]
  · have hp := precision T (F.unit i i.isLt.le) (target u (16 * β) D k)
      (partialTarget u (16 * β) D i) (gap_pos _ _ (small T) hD i.val) x
    refine ⟨hp.1, hp.2, fun y => ?_⟩
    exact (support T (F.unit i i.isLt.le) _ _ (gap_pos _ _ (small T) hD i.val) x y).trans
      (dominates T u D k y (some (some i)))

end

end LongTails.Proofs.RelativeSharpInstance
