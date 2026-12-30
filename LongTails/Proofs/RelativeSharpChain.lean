import LongTails.Proofs.RelativeSharpFacet

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpChain

open RelativeSharpFacet SharpChainGeometry

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def partialTarget (u : ℕ → E) (q D : ℝ) : ℕ → E
  | 0 => 0
  | i + 1 => partialTarget u q D i - (q * gap q D i) • u i

def target (u : ℕ → E) (q D : ℝ) (k : ℕ) :=
  partialTarget u q D k - gap q D k • u k

structure Frame (u : ℕ → E) (k : ℕ) : Prop where
  unit : ∀ i, i ≤ k → ‖u i‖ = 1
  orth : ∀ i j, i < j → j ≤ k → ⟪u i, u j⟫ = 0

variable {u : ℕ → E} {k : ℕ} (F : Frame u k) {q D : ℝ}

include F in
lemma before (q D : ℝ) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    ⟪u j, partialTarget u q D i⟫ = 0 := by
  induction i with
  | zero => simp [partialTarget]
  | succ i ih =>
    rw [partialTarget, inner_sub_right, ih (by omega), real_inner_smul_right, real_inner_comm,
      F.orth i j hi hj, mul_zero, sub_zero]

include F in
lemma after (q D : ℝ) {i j : ℕ} (hi : i < j) (hj : j ≤ k) :
    ⟪u i, partialTarget u q D j⟫ = -(q * gap q D i) := by
  induction j, hi using Nat.le_induction with
  | base =>
    rw [partialTarget, inner_sub_right, before F q D le_rfl (by omega), real_inner_smul_right,
      real_inner_self_eq_norm_sq, F.unit i (by omega)]
    ring
  | succ j h ih =>
    rw [partialTarget, inner_sub_right, ih (by omega), real_inner_smul_right, F.orth i j h (by omega)]
    ring

include F in
lemma coordinate (q D : ℝ) (x : E) {i : ℕ} (hi : i < k) :
    ⟪u i, x - target u q D k⟫ = ⟪u i, x⟫ + q * gap q D i := by
  rw [target, inner_sub_right, inner_sub_right, after F q D hi le_rfl, real_inner_smul_right,
    F.orth i k hi le_rfl]
  ring

include F in
lemma tail (hq : q ^ 2 < 1) (hD : 0 < D) {i : ℕ} (hi : i ≤ k) :
    ‖target u q D k - partialTarget u q D i‖ = gap q D i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [target, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (gap_pos q D hq hD _), F.unit k le_rfl, mul_one]
  | of_succ i hi ih =>
    have h := coordinate F q D (partialTarget u q D i) hi
    rw [before F q D le_rfl hi.le, zero_add, ← neg_sub, inner_neg_right] at h
    rw [partialTarget, show target u q D k - (partialTarget u q D i - (q * gap q D i) • u i) =
      target u q D k - partialTarget u q D i + (q * gap q D i) • u i by abel] at ih
    have ih2 := congrArg (fun v : ℝ => v ^ 2) ih
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (u i), norm_smul,
      F.unit i hi.le, mul_one, Real.norm_eq_abs, sq_abs] at ih2
    have he : ‖target u q D k - partialTarget u q D i‖ ^ 2 = gap q D i ^ 2 := by
      nlinarith [gap_succ_sq q D hq i, ih2,
        congrArg (fun a => (q * gap q D i) * a) h]
    nlinarith [gap_pos q D hq hD i, norm_nonneg (target u q D k - partialTarget u q D i)]

lemma perp_compare {v w z : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v, w⟫ = 0)
    (h : ⟪w, z⟫ ≤ ⟪v, z⟫) (h' : 0 ≤ ⟪w, z⟫) :
    ‖perp w z‖ - ‖perp v z‖ ≤ ⟪v, z⟫ - ⟪w, z⟫ := by
  have h1 := (abs_le.mp (abs_real_inner_le_norm v (perp w z))).2
  rw [hv, one_mul, perp, inner_sub_right, real_inner_smul_right, ho, mul_zero, sub_zero] at h1
  have h2 := (abs_le.mp (abs_real_inner_le_norm w (perp v z))).2
  rw [hw, one_mul, perp, inner_sub_right, real_inner_smul_right, real_inner_comm v w,
    ho, mul_zero, sub_zero] at h2
  change ⟪v, z⟫ ≤ ‖perp w z‖ at h1
  change ⟪w, z⟫ ≤ ‖perp v z‖ at h2
  by_contra! hc
  have hp : 0 < ‖perp w z‖ + ‖perp v z‖ := by linarith [norm_nonneg (perp v z)]
  nlinarith only [perp_sq hv z, perp_sq hw z,
    mul_lt_mul_of_pos_right hc hp, mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr h)]

end

end LongTails.Proofs.RelativeSharpChain
