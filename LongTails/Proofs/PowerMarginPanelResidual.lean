import LongTails.Proofs.PowerMarginPanelTwist

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit PowerMarginErosion

namespace Mask

variable (z : Mask k d) (A B : Grid k d) (σ : ℝ)

lemma view_norm (hσ : σ ∈ Set.Icc (0:ℝ) 1) : ‖view A B σ z‖ ≤ ‖A‖ + ‖B‖ := by
  have ht : 1 ≤ normer σ := by rw [normer,one_le_sqrt]; nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,twist_norm,Real.norm_of_nonneg (inv_nonneg.mpr (normer_pos _).le),
    Real.norm_of_nonneg (div_nonneg hσ.1 (normer_pos _).le)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht))
    (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (normer_pos _)).mpr (hσ.2.trans ht)))

lemma first_diff (hσ : σ ∈ Set.Ioc (0:ℝ) 1) :
    ‖σ⁻¹ • (view A B σ z - normer σ • A)‖ ≤ ‖A‖+‖B‖ := by
  have h := hσ.1
  have := normer_pos σ
  have hh : (normer σ)^2 = 1+σ^2 := sq_sqrt (by positivity)
  have ht : σ⁻¹ * ((normer σ)⁻¹ - normer σ) = -(σ/normer σ) := by
    field_simp
    linarith
  have hu : σ⁻¹*(σ/normer σ) = (normer σ)⁻¹ := by field_simp
  rw [view,add_sub_right_comm,←sub_smul,smul_add,smul_smul,smul_smul,ht,hu]
  have he : 1 ≤ normer σ := by nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,twist_norm,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (normer_pos _).le),
    Real.norm_of_nonneg (div_nonneg h.le (normer_pos _).le)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one this).mpr (hσ.2.trans he)))
    (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ he))

end Mask

end LongTails.Proofs.PowerMarginPanel
open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit PowerMarginErosion

namespace Mask

variable (z : Mask k d) (A B : Grid k d) (σ : ℝ)

variable {s : ℝ} (Z : Grid k d)

noncomputable def clue (A Z : Grid k d) (σ s : ℝ) :=
  normer σ • A - √(s^2-σ^2) • Z

lemma second_diff (hσ : σ ∈ Set.Ioc (0:ℝ) 1) (hs : σ ≤ s) :
    ‖s⁻¹ • (view A B σ z - clue A Z σ s)‖ ≤ ‖A‖+‖B‖+‖Z‖ := by
  have hh := hσ.1
  have ht := hh.trans_le hs
  rw [clue,sub_sub_eq_add_sub,add_sub_right_comm,smul_add,smul_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have hu := first_diff z A B σ hσ
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hu
    exact le_trans (mul_le_mul_of_nonneg_right (by exact inv_anti₀ hh hs :
      s⁻¹ ≤ σ⁻¹) (norm_nonneg _)) hu
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [inv_mul_le_iff₀ ht,mul_one,sqrt_le_iff]
  exact ⟨ht.le,sub_le_self _ (sq_nonneg _)⟩

lemma rough_budget (hσ : σ ∈ Set.Ioc (0:ℝ) 1) (hs : σ ≤ s) :
    ‖σ⁻¹ • (view A B σ z - normer σ • A)‖^2 +
    ‖s⁻¹ • (view A B σ z - clue A Z σ s)‖^2 ≤ 6*(‖A‖^2+‖B‖^2+‖Z‖^2) := by
  apply le_trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (first_diff z A B σ hσ) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (second_diff z A B σ Z hσ hs) 2))
  nlinarith [sq_nonneg (‖A‖-‖B‖),sq_nonneg (‖A‖-‖Z‖),sq_nonneg (‖B‖-‖Z‖)]

end Mask

end LongTails.Proofs.PowerMarginPanel
