import LongTails.Proofs.PowerMarginPanelRows

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

variable {P Q : Memory k d} {x : Point d}

noncomputable def reserve (P : Memory k d) (Z : Grid k d) :=
  ∑ i, ‖(P i)ᗮ.starProjection (Z i)‖^2

lemma reserve_bounds (P : Memory k d) (Z : Grid k d) :
    reserve P Z ∈ Set.Icc (0:ℝ) (‖Z‖^2) := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) _

lemma drop_eq (hp : P ≤ Q) (Z : Grid k d) (i : Fin k) :
    ‖(P i)ᗮ.starProjection (Z i)‖^2 =
    ‖(Q i)ᗮ.starProjection (Z i)‖^2 + ‖(Q i).starProjection ((P i)ᗮ.starProjection (Z i))‖^2 := by
  have he : (Q i)ᗮ.starProjection ((P i)ᗮ.starProjection (Z i)) =
      (Q i)ᗮ.starProjection (Z i) := by
    rw [Submodule.starProjection_orthogonal_val (K:=P i),map_sub]
    have hm : (P i).starProjection (Z i) ∈ Q i := hp i ((P i).orthogonalProjectionOnto (Z i)).2
    rw [Submodule.starProjection_orthogonal_apply_eq_zero hm,sub_zero]
  rw [←he,add_comm]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection _ _

lemma reserve_step (hp : P ≤ Q) (Z : Grid k d) :
    reserve P Z = reserve Q Z + ∑ i, ‖(Q i).starProjection ((P i)ᗮ.starProjection (Z i))‖^2 := by
  rw [reserve,reserve,←sum_add_distrib]
  exact sum_congr rfl fun i _ => drop_eq hp Z i

lemma reserve_mono (hp : P ≤ Q) (Z : Grid k d) : reserve Q Z ≤ reserve P Z := by
  rw [reserve_step hp Z]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma ticket (i : Fin k) (hx : 0 < ‖rem P x i‖) (hm : axis P x i ∈ Q i)
    (Z : Grid k d) : |⟪axis P x i,Z i⟫| ≤
      ‖(Q i).starProjection ((P i)ᗮ.starProjection (Z i))‖ := by
  have ht : axis P x i ∈ (P i)ᗮ :=
    (P i)ᗮ.smul_mem _ (((P i)ᗮ).orthogonalProjectionOnto x).2
  have he := abs_real_inner_le_norm (axis P x i)
    ((Q i).starProjection ((P i)ᗮ.starProjection (Z i)))
  rwa [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hm,← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr ht,unit_axis _ _ _ hx,one_mul] at he

lemma flags (J : Finset (Fin k)) (A B : Grid k d) (L : ℝ)
    (hf : ∀ i ∈ J, 0 < ‖rem P x i‖ ∧
      (L^2 ≤ |⟪axis P x i,A i⟫| ∨ L^2 ≤ |⟪axis P x i,B i⟫|)) :
    J.card*L^4 + (reserve (store P x J) A + reserve (store P x J) B) ≤
      reserve P A + reserve P B := by
  rw [reserve_step (retained P x J) A,reserve_step (retained P x J) B,
    add_add_add_comm (reserve (store P x J) A),add_comm (J.card*L^4),←sum_add_distrib]
  apply add_le_add le_rfl
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun i _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',ht⟩ := hf i hi
  have hh := ticket i hi' (axis_revealed _ _ _ hi)
  rw [show L^4=(L^2)^2 by ring]
  rcases ht with h|h
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sq_nonneg _) (h.trans (hh A)) _) (sq_nonneg _)
  exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (sq_nonneg _) (h.trans (hh B)) _)

end LongTails.Proofs.PowerMarginPanel
