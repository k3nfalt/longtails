import LongTails.Proofs.PowerMarginErosionWitness
import LongTails.Setups.StronglyConvexDueling

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

abbrev Grid (k d : ℕ) := PiLp 2 (fun _ : Fin k => Point d)
abbrev Memory (k d : ℕ) := Fin k → Submodule ℝ (Point d)

lemma size : finrank ℝ (Grid k d) = k*d := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => Point d)
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype]
  simp [Point]

noncomputable def embed (i : Fin k) (x : Point d) : Grid k d := PiLp.single 2 i x

@[simp] lemma part (i j : Fin k) (x : Point d) :
    embed i x j = if j=i then x else 0 := by simp only [embed,PiLp.single_apply]

@[simp] lemma embed_norm (i : Fin k) (x : Point d) : ‖embed i x‖ = ‖x‖ :=
  PiLp.norm_single _ _ _ _

@[simp] lemma embed_inner (i : Fin k) (x : Point d) (Z : Grid k d) :
    ⟪embed i x,Z⟫ = ⟪x,Z i⟫ := by
  rw [PiLp.inner_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

variable (P : Memory k d) (x : Point d) (i : Fin k)

noncomputable def rem := (P i)ᗮ.starProjection x

noncomputable def axis := ‖rem P x i‖⁻¹ • rem P x i

noncomputable def test := embed i (axis P x i)

lemma rem_norm : ‖rem P x i‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ _

lemma rem_split : x - rem P x i ∈ P i := by
  rw [rem,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
  exact ((P i).orthogonalProjectionOnto x).2

lemma orth {w : Point d} (hw : w ∈ P i) : ⟪axis P x i,w⟫ = 0 := by
  rw [axis,real_inner_smul_left,rem,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_inner_eq_zero x w hw,mul_zero]

lemma tested : ⟪test P x i,embed i x⟫ = ‖rem P x i‖ := by
  simp only [test,embed_inner,part,ite_true]
  have h := orth P x i (rem_split P x i)
  rw [inner_sub_right,sub_eq_zero] at h
  rw [h,axis,real_inner_smul_left,real_inner_self_eq_norm_sq]
  by_cases h₀ : rem P x i = 0
  · simp [h₀]
  rw [sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h₀)]

lemma norm_test (h : 0 < ‖rem P x i‖) : ‖test P x i‖ = 1 := by
  rw [test,embed_norm,axis,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

lemma unit_axis (h : 0 < ‖rem P x i‖) : ‖axis P x i‖ = 1 := by
  simpa only [test,embed_norm] using norm_test P x i h

noncomputable def store (J : Finset (Fin k)) : Memory k d :=
  fun j => if j ∈ J then P j ⊔ Submodule.span ℝ {x} else P j

lemma retained (J : Finset (Fin k)) : P ≤ store P x J := by
  intro j
  unfold store
  split
  · exact le_sup_left
  exact le_rfl

lemma revealed {J : Finset (Fin k)} (hi : i ∈ J) : x ∈ store P x J i := by
  rw [store,ite_eq_left hi]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

lemma axis_revealed {J : Finset (Fin k)} (hi : i ∈ J) : axis P x i ∈ store P x J i := by
  apply Submodule.smul_mem
  have h := (retained P x J i) (rem_split P x i)
  simpa only [sub_sub_cancel] using
    (store P x J i).sub_mem (revealed P x i hi) h

end LongTails.Proofs.PowerMarginPanel
