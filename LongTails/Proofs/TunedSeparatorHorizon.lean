import LongTails.Proofs.TunedSeparatorDynamics
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Proofs.TunedSeparatorDynamics

namespace LongTails.Proofs.TunedSeparatorHorizon

lemma fails {g c m α η : ℝ} (hg : 0 < g) (hc : 1/16 ≤ c)
    (hm : 1/4 ≤ m) (_hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1/64)
    (hη : 0 < η) (t : ℕ)
    (ht : (t : ℝ)*α*g^2 ≤ 1/1048576 ∨ 8*η*g^2*α*t ≤ Real.log (1/(16*α))) :
    (firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0) ∨
      rareScore g η (path g c m α η t) ≤ 0 := by
  right
  by_contra! hpos
  let s := path g c m α η
  let A := fun j => (s j).x + (s j).z
  have inc (j : ℕ) : A (j+1) = A j + 2*m*(Real.sigmoid (-firstScore g c η (s j)) +
      Real.sigmoid (-secondScore g c η (s j))) := by
    dsimp only [A, s]
    rw [path_succ, common_increment]
  have mono : Monotone A := monotone_nat_of_le_succ fun j => by
    rw [inc]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith)
      (add_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)))
  change 0 < (η*g^2)*(-(s t).x+3*(s t).z) at hpos
  have hx := pos_of_mul_pos_right hpos (by positivity : 0 ≤ η*g^2)
  have hz : (s t).z ≤ α*t := (rare_mass hα.le t).2
  have hend : A t < 4*α*t := by dsimp [A]; linarith
  have bounds (j : ℕ) (hj : j ≤ t) : |(s j).x| ≤ 4*α*t := by
    have low : 0 ≤ A j := by simpa [A, s, path] using mono (Nat.zero_le j)
    have high := (mono hj).trans hend.le
    obtain ⟨hl, hu⟩ := rare_mass (g := g) (c := c) (m := m) (η := η) hα.le j
    have hj' : (j : ℝ) ≤ t := by exact_mod_cast hj
    change 0 ≤ (s j).z at hl
    change (s j).z ≤ _ at hu
    dsimp only [A] at low high
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hj' hα.le]
  let L := Real.log (1/(16*α))
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    refine Real.exp_one_lt_three.le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc' : 0 < c := by linarith
  have common (j : ℕ) (hj : j ≤ t) :
      firstScore g c η (s j) ≤ L ∨ secondScore g c η (s j) ≤ L := by
    by_cases hs : 8*η*g^2*α*t ≤ L
    · have hsum : firstScore g c η (s j) + 2*secondScore g c η (s j) = 6*η*g^2*(s j).x := by
        unfold firstScore secondScore axial
        field_simp
        ring
      by_contra! hh
      nlinarith only [hsum, hh.1, hh.2, hs,
        mul_le_mul_of_nonneg_left (abs_le.mp (bounds j hj)).2 (by positivity : 0 ≤ η*g^2)]
    · have htime := ht.resolve_right hs
      have hk : 8192 ≤ η*c := by
        nlinarith only [hs, hL, mul_le_mul_of_nonneg_left hc hη.le,
          mul_le_mul_of_nonneg_left htime hη.le]
      have hb (i : ℕ) (hi : i ≤ j) : |axial g c (s i)| ≤ 1/32 := by
        unfold axial
        rw [abs_div, abs_of_pos hc', div_le_iff₀ hc', abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2*g^2)]
        nlinarith only [htime, hc,
          mul_le_mul_of_nonneg_left (bounds i (hi.trans hj)) (sq_nonneg g)]
      exact (common_failure_of_axial hk j hb).imp (fun h => h.trans (by linarith))
        (fun h => h.trans (by linarith))
  have hweight : 4*α ≤ 2*m*Real.sigmoid (-L) := by
    unfold L
    rw [Real.sigmoid_def, neg_neg, Real.exp_log (by positivity)]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hα')]
  have lower (j : ℕ) (hj : j ≤ t) : 4*α*j ≤ A j := by
    induction j with
    | zero => simp [A, s, path]
    | succ j ih =>
      have hmass : Real.sigmoid (-L) ≤ Real.sigmoid (-firstScore g c η (s j)) +
          Real.sigmoid (-secondScore g c η (s j)) := by
        rcases common j (by omega) with h | h
        · exact le_add_of_le_of_nonneg (Real.sigmoid_le (neg_le_neg h)) (Real.sigmoid_nonneg _)
        · exact le_add_of_nonneg_of_le (Real.sigmoid_nonneg _) (Real.sigmoid_le (neg_le_neg h))
      rw [inc, Nat.cast_succ, mul_add, mul_one]
      exact add_le_add (ih (by omega)) (hweight.trans (mul_le_mul_of_nonneg_left hmass (by linarith)))
  exact hend.not_ge (lower t le_rfl)

end LongTails.Proofs.TunedSeparatorHorizon
