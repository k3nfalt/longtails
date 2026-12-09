import LongTails.Proofs.GaussNewton.LowerSmooth

noncomputable section
namespace GaussNewton.Lower
open InnerProductSpace
open scoped Gradient RealInnerProductSpace

def scaled {n : ℕ} (g : V n → ℝ) (a b c : ℝ) (x : V n) := a*g (b • x) + c

lemma scaled_deriv {n : ℕ} {g : V n → ℝ} {a b c : ℝ} (x : V n) {d : V n}
    (hg : HasGradientAt g d (b • x)) :
    HasGradientAt (scaled g a b c) ((a*b) • d) x := by
  let S := b • ContinuousLinearMap.id ℝ (V n)
  have h := ((hg.hasFDerivAt.comp x S.hasFDerivAt).const_mul a).add_const c
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · rfl
  ext z
  simp [toDual_apply_apply, S]
  ring

lemma grad_lip_to_contDiff {n : ℕ} (f : V n → ℝ) (d : V n → V n)
    (hd : ∀ x, HasGradientAt f (d x) x) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x y, ‖d x-d y‖ ≤ L*‖x-y‖) : ContDiff ℝ 1 f := by
  have lip : LipschitzWith ⟨L,hL⟩ d := LipschitzWith.of_dist_le_mul
    (fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hl x y)
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨_, (toDual ℝ (V n)).continuous.comp lip.continuous, fun x ↦ (hd x).hasFDerivAt⟩

lemma scaled_lipschitz {n : ℕ} {g : V n → ℝ} {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : Differentiable ℝ g)
    (hl : ∀ x y, ‖∇ g x-∇ g y‖ ≤ K*‖x-y‖) (x y : V n) :
    ‖∇ (scaled g a b c) x-∇ (scaled g a b c) y‖ ≤ (a*b^2*K)*‖x-y‖ := by
  rw [(scaled_deriv x (hg _).hasGradientAt).gradient, (scaled_deriv y (hg _).hasGradientAt).gradient,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ha hb)]
  calc
    _ ≤ a*b*(K*‖b • x - b • y‖) := mul_le_mul_of_nonneg_left (hl _ _) (by positivity)
    _ = _ := by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb]; ring

def basisVec {n : ℕ} (i : Fin n) := EuclideanSpace.single i (1 : ℝ)

def vectorize {n m : ℕ} (i : Fin m) (R : V n → ℝ) (x : V n) : V m :=
  R x • basisVec i

lemma vectorize_deriv {n m : ℕ} (i : Fin m) {R : V n → ℝ} {x d : V n}
    (hg : HasGradientAt R d x) :
    HasFDerivAt (vectorize i R) (rankOne ℝ (basisVec i) d) x := by
  exact hg.hasFDerivAt.smul_const _

@[simp] lemma vectorize_norm {n m : ℕ} (i : Fin m) (R : V n → ℝ) (x : V n) :
    ‖vectorize i R x‖ = |R x| := by simp [vectorize, norm_smul, basisVec]

lemma vectorize_lipschitz {n m : ℕ} (i : Fin m) {d : V n → V n} {L : ℝ}
    (hl : ∀ x y, ‖d x-d y‖ ≤ L*‖x-y‖) (x y : V n) :
    ‖rankOne ℝ (basisVec i) (d x)-rankOne ℝ (basisVec i) (d y)‖ ≤ L*‖x-y‖ := by
  rw [← map_sub, norm_rankOne]
  simpa [basisVec] using hl x y

lemma vectorize_rows {n m : ℕ} (i : Fin m) (g : V n) (u : V m) :
    (rankOne ℝ (basisVec i) g).adjoint u = u i • g := by
  simp [basisVec, rankOne_apply, EuclideanSpace.inner_single_left]

end GaussNewton.Lower
