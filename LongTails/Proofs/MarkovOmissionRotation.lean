import LongTails.Proofs.AbcHardSimulation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

open scoped RealInnerProductSpace
open Submodule

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction

variable {d K : ℕ}

noncomputable def turn (a : Space d) : Space d ≃ₗᵢ[ℝ] Space d :=
  reflection (ℝ ∙ a)ᗮ

lemma turn_apply (a x : Space d) (ha : ‖a‖ ^ 2 = 2) :
    turn a x = x - ⟪a,x⟫ • a := by
  rw [turn, reflection_orthogonal_apply, reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ha, neg_sub, two_smul, ← add_smul]
  rw [show ⟪a,x⟫ / 2 + ⟪a,x⟫ / 2 = ⟪a,x⟫ by ring]

lemma turn_close (a b x : Space d) (ha : ‖a‖ ^ 2 = 2) (hb : ‖b‖ ^ 2 = 2) :
    ‖turn a x - turn b x‖ ≤ 4 * ‖a-b‖ * ‖x‖ := by
  have he : turn a x - turn b x = ⟪b,x⟫ • (b-a) + ⟪b-a,x⟫ • a := by
    rw [turn_apply _ _ ha, turn_apply _ _ hb, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_sub_rev b a]
  have h1 := mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) b x) (norm_nonneg (a-b))
  have h2 := mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) (b-a) x) (norm_nonneg a)
  rw [norm_sub_rev b a] at h2
  apply (add_le_add h1 h2).trans
  have hc := mul_le_mul_of_nonneg_right (show ‖a‖ + ‖b‖ ≤ 4 by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])
    (mul_nonneg (norm_nonneg (a-b)) (norm_nonneg x))
  linarith

noncomputable def turns (u : Fin K → Space d) :
    List (Fin K) → (Space d ≃ₗᵢ[ℝ] Space d)
  | [] => LinearIsometryEquiv.refl ℝ _
  | i :: l => (turns u l).trans (turn (u i))

lemma turns_close (u v : Fin K → Space d) (l : List (Fin K)) (x : Space d)
    (hu : ∀ i, ‖u i‖ ^ 2 = 2) (hv : ∀ i, ‖v i‖ ^ 2 = 2)
    (δ : ℝ) (h : ∀ i, ‖u i - v i‖ ≤ δ) :
    ‖turns u l x - turns v l x‖ ≤ l.length * (4 * δ * ‖x‖) := by
  induction l with
  | nil => simp [turns]
  | cons i l ih =>
    simp only [turns, LinearIsometryEquiv.trans_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (turn (u i) (turns v l x)) _).trans
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    have ht := turn_close _ _ (turns v l x) (hu i) (hv i)
    rw [LinearIsometryEquiv.norm_map] at ht
    nlinarith [mul_le_mul_of_nonneg_right (h i) (norm_nonneg x)]

lemma turns_image (e u : Fin K → Space d) (i : Fin K)
    (hn : ‖e i‖ = ‖u i‖)
    (he : ∀ j, j ≠ i → ⟪e j - u j, e i⟫ = 0)
    (hu : ∀ j, j ≠ i → ⟪e j - u j, u i⟫ = 0)
    (l : List (Fin K)) (hl : l.Nodup) :
    turns (fun j => e j - u j) l (e i) = if i ∈ l then u i else e i := by
  induction l with
  | nil => simp [turns]
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    rw [turns, LinearIsometryEquiv.trans_apply, ih ht]
    by_cases h : j = i
    · subst j
      rw [ite_eq_right hj, ite_eq_left (List.mem_cons_self ..)]
      exact reflection_sub hn
    · simp only [List.mem_cons, Ne.symm h, false_or]
      split
      · apply reflection_mem_subspace_eq_self
        rw [mem_orthogonal_singleton_iff_inner_left, real_inner_comm, hu j h]
      · apply reflection_mem_subspace_eq_self
        rw [mem_orthogonal_singleton_iff_inner_left, real_inner_comm, he j h]

end LongTails.Proofs.MarkovOmission
