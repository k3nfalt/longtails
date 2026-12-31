import LongTails.Proofs.PowerMarginGlue
import Mathlib.Analysis.Real.Pi.Bounds

open Real Finset

namespace LongTails.Proofs.PowerMarginJet

open PowerMarginTiles

lemma terms {k : ℕ} (hk : k ≤ 3) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {f g : ℝ → ℝ} {x : ℝ} {S : Finset ℕ} (hs : S ⊆ range (k+1))
    (hf : ∀ j ∈ S, |iteratedDeriv j f x| ≤ A)
    (hg : ∀ j ∈ S, |iteratedDeriv (k-j) g x| ≤ B) :
    |∑ j ∈ S, (k.choose j:ℝ) * iteratedDeriv j f x * iteratedDeriv (k-j) g x| ≤
      8*A*B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ j ∈ S, (k.choose j:ℝ) ≤ 8 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.cast_nonneg _)).trans ?_
    rw [←Nat.cast_sum,Nat.sum_range_choose]
    interval_cases k <;> norm_num
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha) hb
  rw [sum_mul,sum_mul] at he
  refine le_trans (sum_le_sum fun i hi => ?_) he
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  gcongr
  · exact hf i hi
  · exact hg i hi

lemma transition_est (x : ℝ) {k : ℕ} (hk : k ≤ 3) :
    |iteratedDeriv k smoothTransition x| ≤ (2^20:ℝ)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
  by_cases h : k = 0
  · simpa only [h,iteratedDeriv_zero,pow_zero,abs_of_nonneg (smoothTransition.nonneg x)] using
      smoothTransition.le_one x
  let F := fun j : ℕ => (k.choose j:ℝ) * iteratedDeriv j denom x *
    iteratedDeriv (k-j) smoothTransition x
  let S := (range (k+1)).erase 0
  have hs : |∑ j ∈ S, F j| ≤ 8*4096*(2^20:ℝ)^(k-1) := by
    refine terms (f:=denom) (g:=smoothTransition) hk (by norm_num) (by positivity)
      (erase_subset _ _) ?_ ?_
    · intro j hj
      exact denom_bound x (by have := mem_range.mp (mem_of_mem_erase hj); omega)
    intro j hj
    have hj' := (mem_erase.mp hj).1
    exact (ih (k-j) (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have he : iteratedDeriv k expNegInvGlue x = (∑ j ∈ S, F j) +
      denom x * iteratedDeriv k smoothTransition x := by
    have hfun : expNegInvGlue = fun y => denom y * smoothTransition y := by
      funext y
      exact (mul_div_cancel₀ _ (smoothTransition.pos_denom y).ne').symm
    conv => lhs; rw [hfun,iteratedDeriv_fun_mul (denom_smooth k).contDiffAt
      smoothTransition.contDiff.contDiffAt]
    change ∑ j ∈ range (k+1), F j = _
    rw [← sum_erase_add _ F (mem_range.mpr (by omega : 0 < k+1))]
    simp [S,F]
  have hl : |denom x * iteratedDeriv k smoothTransition x| ≤ 2048 +
      8*4096*(2^20:ℝ)^(k-1) := by
    rw [eq_sub_of_add_eq' he.symm]
    exact (abs_sub _ _).trans (add_le_add (glue_bound x hk) hs)
  have hm := mul_le_mul_of_nonneg_right (denom_min x)
    (abs_nonneg (iteratedDeriv k smoothTransition x))
  rw [abs_mul,abs_of_pos (show 0 < denom x from smoothTransition.pos_denom x)] at hl
  have hu := hm.trans hl
  clear hl hm he hs ih
  interval_cases k
  · exact (h rfl).elim
  all_goals norm_num at hu ⊢; linarith

end LongTails.Proofs.PowerMarginJet
