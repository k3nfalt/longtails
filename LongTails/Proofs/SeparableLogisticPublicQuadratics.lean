import LongTails.Algorithms.SeparableLogisticPublicCertificate
import Mathlib.Tactic

open scoped RealInnerProductSpace
open LongTails.Algorithms.SeparableLogisticPublicCertificate

namespace LongTails.Proofs.SeparableLogisticPublicQuadratics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def cap (z : E) (h c : ℝ) : Quadratic E where
  offset := h - c * ‖z‖ ^ 2
  linear := (2 * c) • z
  curvature := c

lemma cap_value (z w : E) (h c : ℝ) :
    (cap z h c).value w = h - c * ‖w-z‖ ^ 2 := by
  rw [Quadratic.value, cap, norm_sub_sq_real, real_inner_smul_left, real_inner_comm z w]
  ring

lemma supporting_cap {K : Set E} (hK : IsCompact K) (z : E) (h : ℝ)
    (f : E → ℝ) (hf : Continuous f) (hz : z ∈ K → h < f z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w ∈ K, (cap z h c).value w < f w := by
  let U (i : ℕ) := {w : E | h - i * ‖w-z‖ ^ 2 < f w}
  have ho (i : ℕ) : IsOpen (U i) := isOpen_lt (by fun_prop) hf
  have hm : Monotone U := by
    intro i j hij w hw
    change h - _ * _ < f w at hw ⊢
    linarith only [hw,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : (i : ℝ) ≤ j)
      (sq_nonneg ‖w-z‖)]
  have hcov : K ⊆ ⋃ i, U i := by
    intro w hw
    by_cases he : w = z
    · subst w
      exact Set.mem_iUnion.mpr ⟨0, by simpa [U] using hz hw⟩
    have hd : 0 < ‖w-z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    obtain ⟨i, hi⟩ := exists_nat_gt ((h - f w)/‖w-z‖ ^ 2)
    exact Set.mem_iUnion.mpr ⟨i, by change h - _ * _ < _; linarith only [(div_lt_iff₀ hd).mp hi]⟩
  obtain ⟨i, hi⟩ := hK.elim_directed_cover U ho hcov hm.directed_le
  exact ⟨i, Nat.cast_nonneg _, fun w hw => by rw [cap_value]; exact hi hw⟩

end LongTails.Proofs.SeparableLogisticPublicQuadratics
