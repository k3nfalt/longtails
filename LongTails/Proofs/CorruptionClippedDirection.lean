import LongTails.Proofs.HeavyTailedHighProbabilityBlock
import LongTails.Algorithms.CorruptionClippedSearch
import LongTails.Proofs.FiniteVarianceBatch

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Algorithms.CorruptionClippedSearch
open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m : ℕ}

def debt (ε R : ℝ) (u : E) (z : Fin m → E) :=
  64 / ε * ‖(1 / (m : ℝ)) • ∑ i, z i - u‖ ^ 2 +
    256 / R * (1 + ‖u‖ / R) * ((1 / (m : ℝ)) * ∑ i, ‖z i - u‖ ^ 2)

def faults (y z : Fin m → E) : ℕ := by
  classical
  exact ∑ i, if y i = z i then 0 else 1

lemma direction_le (v : E) : ‖direction v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [h, direction]
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma alignment (u v : E) : ‖u‖ ≤ ⟪u, direction v⟫ + 2 * ‖v - u‖ := by
  have he : ⟪v, direction v⟫ = ‖v‖ := by
    by_cases h : v = 0
    · simp [h]
    rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.mpr h
    field_simp
  have hi := (real_inner_le_norm (v - u) (direction v)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (direction_le v))
  rw [inner_sub_left, he] at hi
  linarith [norm_sub_norm_le v u, norm_sub_norm_le u v, norm_sub_rev u v]

lemma batch_shift {R : ℝ} (hR : 0 < R) (y z : Fin m → E) :
    ‖batch R y - batch R z‖ ≤ 2 * R * faults y z / m := by
  classical
  rw [batch, batch, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h : ‖∑ i, (clip R (y i) - clip R (z i))‖ ≤ 2 * R * faults y z := by
    refine (norm_sum_le _ _).trans ?_
    rw [faults, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with he
    · simp [he]
    · push_cast
      exact (norm_sub_le _ _).trans (by linarith [norm_clip_le hR.le (y i), norm_clip_le hR.le (z i)])
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq (by ring)

lemma close_batch {R : ℝ} (hR : 0 < R) (u : E) (hu : ‖u‖ ≤ R / 2) (z : Fin m → E) :
    ‖batch R z - u‖ ≤ ‖(1 / (m : ℝ)) • ∑ i, z i - u‖ +
      2 / R * ((1 / (m : ℝ)) * ∑ i, ‖z i - u‖ ^ 2) := by
  let v := (1 / (m : ℝ)) • ∑ i, z i
  have h : ‖v - batch R z‖ ≤ 2 / R * ((1 / (m : ℝ)) * ∑ i, ‖z i - u‖ ^ 2) := by
    unfold v batch
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hh := clip_residual_le_moment (p := 2) hR (by norm_num) hu (z i)
    norm_num [Real.rpow_two] at hh
    exact hh.trans_eq (by ring)
  have ht := norm_sub_le (v - u) (v - batch R z)
  rw [show v - u - (v - batch R z) = batch R z - u by abel] at ht
  exact ht.trans (add_le_add le_rfl h)

lemma far_batch {R : ℝ} (hR : 0 < R) (u : E) (z : Fin m → E) (hm : 0 < m) :
    ‖batch R z - clip R u‖ ≤ R / 64 +
      64 / R * ((1 / (m : ℝ)) * ∑ i, ‖z i - u‖ ^ 2) := by
  have hm' : (0 : ℝ) < m := by positivity
  rw [batch, RobustGradient.finite_mean_centered (X := fun v : E => clip R v) (clip R u) m hm z,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h (v : E) : ‖clip R v - clip R u‖ ≤ R / 64 + 64 / R * ‖v - u‖ ^ 2 := by
    apply (LongTails.Proofs.HeavyTailedHighProbabilityBlock.clip_nonexpansive hR.le v u).trans
    field_simp
    nlinarith [sq_nonneg (R - 64 * ‖v - u‖)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => h (z i))) (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma direction_cost {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (hm : 0 < m)
    (u : E) (y z : Fin m → E) :
    7 / 8 * ‖u‖ ≤ ⟪u, direction (batch R y)⟫ + ε / 32 + debt ε R u z +
      4 * (R + ‖u‖) / m * faults y z := by
  let b := (1 / (m : ℝ)) * ∑ i, ‖z i - u‖ ^ 2
  let a := ‖(1 / (m : ℝ)) • ∑ i, z i - u‖
  have hb : 0 ≤ b := by unfold b; positivity
  have hu := norm_nonneg u
  have hshift := batch_shift hR y z
  have ht (w : E) : ‖batch R y - w‖ ≤ 2 * R * faults y z / m + ‖batch R z - w‖ := by
    simpa only [dist_eq_norm] using (dist_triangle (batch R y) (batch R z) w).trans
      (add_le_add (by simpa only [dist_eq_norm] using hshift) le_rfl)
  change _ ≤ _ + _ + (64 / ε * a ^ 2 + 256 / R * (1 + ‖u‖ / R) * b) + _
  by_cases hc : ‖u‖ ≤ R / 2
  · have ha : 2 * a ≤ ε / 32 + 64 / ε * a ^ 2 := by
      field_simp
      nlinarith [sq_nonneg (ε - 32 * a)]
    have hclose : ‖batch R z - u‖ ≤ a + 2 / R * b := close_batch hR u hc z
    have hd : 2 * (2 / R * b) ≤ 256 / R * (1 + ‖u‖ / R) * b := by
      apply le_trans (b := (2 * (2 / R)) * b) (by exact le_of_eq (by ring))
      apply mul_le_mul_of_nonneg_right _ hb
      field_simp
      linarith
    have hp : 2 * (2 * R * faults y z / m) ≤ 4 * (R + ‖u‖) / m * faults y z := by
      field_simp
      nlinarith [mul_nonneg hu (Nat.cast_nonneg (faults y z) : (0:ℝ) ≤ _)]
    linarith [alignment u (batch R y), ht u]
  let s := max 1 (‖u‖ / R)
  have hs : 0 ≤ s := by unfold s; positivity
  have hs1 : s ≤ 1 + ‖u‖ / R :=
    max_le (by simp; positivity) (by linarith)
  have hs2 : s * R ≤ 2 * ‖u‖ := by
    unfold s
    rw [max_mul_of_nonneg _ _ hR.le, div_mul_cancel₀ _ hR.ne']
    exact max_le (by linarith) (by linarith)
  have he : s • clip R u = u := by
    by_cases h : ‖u‖ ≤ R
    · simp [s, max_eq_left ((div_le_one hR).mpr h), clip_eq_self h]
    have hu' : 0 < ‖u‖ := by linarith
    unfold s clip
    rw [ite_eq_right h, max_eq_right ((one_le_div hR).mpr (by linarith)), smul_smul,
      show ‖u‖ / R * (R / ‖u‖) = 1 by field_simp, one_smul]
  have h := mul_le_mul_of_nonneg_left (alignment (clip R u) (batch R y)) hs
  rw [← Real.norm_of_nonneg hs, ← norm_smul, he, Real.norm_of_nonneg hs,
    mul_add, ← real_inner_smul_left, he] at h
  have hf : ‖batch R z - clip R u‖ ≤ R / 64 + 64 / R * b := far_batch hR u z hm
  have hi := mul_le_mul_of_nonneg_left ((ht (clip R u)).trans (add_le_add le_rfl hf)) hs
  have hcost := mul_le_mul_of_nonneg_right hs1
    (show 0 ≤ 2 * R * faults y z / m + 64 / R * b by positivity)
  have heq : (1 + ‖u‖ / R) * (2 * R * faults y z / m) =
      2 * (R + ‖u‖) / m * faults y z := by field_simp
  rw [mul_add, mul_add, heq] at hcost
  have hh : 0 ≤ 64 / ε * a ^ 2 := by positivity
  have hh' : 0 ≤ (1 + ‖u‖ / R) * (64 / R * b) := by positivity
  simp only [div_eq_mul_inv] at *
  linarith

end

end LongTails.Proofs.CorruptionClippedSearch
