import LongTails.Proofs.TunedSeparatorDynamics
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Proofs.TunedSeparatorDynamics

namespace LongTails.Proofs.TunedSeparatorHorizon

lemma fails {g c m α η : ℝ} (hc : 1/16 ≤ c)
    (hm : 1/4 ≤ m) (hα : 0 < α) (hα' : α ≤ 1/64)
    (hη : 0 < η) (t : ℕ)
    (ht : (t : ℝ)*α*g^2 ≤ 1/1048576 ∨ 8*η*g^2*α*t ≤ Real.log (1/(16*α))) :
    rareScore g η (path g c m α η t) ≤ 0 := by
  by_contra! hpos
  let s := path g c m α η
  let A := fun j => commonMass (s j)
  change 0 < (η*g^2)*(-(s t).x+3*(s t).z) at hpos
  have hx := pos_of_mul_pos_right hpos (by positivity : 0 ≤ η*g^2)
  have hz : (s t).z ≤ α*t := (rare_mass hα.le t).2
  have hend : A t < 4*α*t := by dsimp [A, commonMass]; linarith
  let L := Real.log (1/(16*α))
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    refine Real.exp_one_lt_three.le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu : 8*η*g^2*α*t+2*0 ≤ max L (η/131072) := by
    rw [le_max_iff]
    rcases ht with h | h
    · right
      linarith only [mul_le_mul_of_nonneg_left h hη.le]
    · exact Or.inl (by simpa [L] using h)
  have common := common_ceiling (g := g) (α := α) (η := η) hc (show 0 ≤ m by linarith) hα.le hη hL le_rfl t
    (by rw [neg_zero]; exact hpos.le) hu
  have hweight : 4*α ≤ 2*m*Real.sigmoid (-L) := by
    unfold L
    rw [Real.sigmoid_def, neg_neg, Real.exp_log (by positivity)]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hα')]
  have lower (j : ℕ) (hj : j ≤ t) : 4*α*j ≤ A j := by
    induction j with
    | zero => simp [A, s, path, commonMass]
    | succ j ih =>
      have hmass : Real.sigmoid (-L) ≤ Real.sigmoid (-firstScore g c η (s j)) +
          Real.sigmoid (-secondScore g c η (s j)) := by
        rcases common j (by omega) with h | h
        · exact le_add_of_le_of_nonneg (Real.sigmoid_le (neg_le_neg h)) (Real.sigmoid_nonneg _)
        · exact le_add_of_nonneg_of_le (Real.sigmoid_nonneg _) (Real.sigmoid_le (neg_le_neg h))
      have inc : A (j+1) = A j + 2*m*(Real.sigmoid (-firstScore g c η (s j)) +
          Real.sigmoid (-secondScore g c η (s j))) := by
        dsimp only [A, s]
        rw [path_succ, common_increment]
      rw [inc, Nat.cast_succ, mul_add, mul_one]
      exact add_le_add (ih (by omega)) (hweight.trans (mul_le_mul_of_nonneg_left hmass (by linarith)))
  exact hend.not_ge (lower t le_rfl)

end LongTails.Proofs.TunedSeparatorHorizon
