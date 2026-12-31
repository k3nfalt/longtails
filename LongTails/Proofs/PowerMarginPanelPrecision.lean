import LongTails.Proofs.PowerMarginPanelInside
import LongTails.Proofs.PowerMarginPanelCodes

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

variable {P : Memory k d} {x : Point d} {i : Fin k} {H G : Grid k d} {q τ L : ℝ}
    {J : Finset (Fin k)}

def precision (P : Memory k d) (G H : Grid k d) (q : ℝ) :=
  ∀ i, ∀ y ∈ P i, |⟪y,G i-H i⟫| ≤ q*‖y‖

lemma precision.alike (h : precision P G H q) (hq : 0 ≤ q) {w : Width}
    (hw : q ≤ w.q) (hx : ‖x‖ ≤ 1) :
    w.Alike P x G H := by
  intro i
  simp only [Width.prior,embed_inner,←inner_sub_right]
  have hp : ‖x-rem P x i‖ ≤ 1 := by
    rw [rem,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
    exact (Submodule.norm_starProjection_apply_le _ _).trans hx
  exact (h _ _ (rem_split _ _ _)).trans ((mul_le_of_le_one_right hq hp).trans hw)

lemma direction {y : Point d} (hi : i ∈ J) (h : y ∈ store P x J i) :
    ∃ a : ℝ, (P i)ᗮ.starProjection y = a • axis P x i := by
  rw [store,ite_eq_left hi] at h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨c*‖rem P x i‖,?_⟩
  rw [map_add,Submodule.starProjection_orthogonal_apply_eq_zero hu,zero_add,map_smul]
  change c • rem P x i = _ • _
  rw [axis,mul_smul,smul_smul ‖rem P x i‖]
  by_cases hz : rem P x i = 0
  · simp [hz]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

lemma precision.extend (h : precision P G H q) (hq : 0 ≤ q) (ht : 0 ≤ τ)
    (hf : ∀ i ∈ J, 0 < ‖rem P x i‖)
    (he : ∀ i ∈ J, |⟪axis P x i,G i-H i⟫| ≤ τ) :
    precision (store P x J) G H (q+τ) := by
  intro j y hy
  rw [add_mul]
  by_cases hj : j ∈ J
  case neg =>
    rw [store,ite_eq_right hj] at hy
    exact le_add_of_le_of_nonneg (h _ _ hy) (by positivity)
  obtain ⟨a,ha⟩ := direction hj hy
  have hn := Submodule.norm_starProjection_apply_le (P j)ᗮ y
  rw [ha,norm_smul,unit_axis _ _ _ (hf _ hj),mul_one,Real.norm_eq_abs] at hn
  have h₁ := h j ((P j).starProjection y) ((P j).orthogonalProjectionOnto y).2
  have h₂ : |⟪(P j)ᗮ.starProjection y,G j-H j⟫| ≤ τ*‖y‖ := by
    rw [ha,real_inner_smul_left,abs_mul,mul_comm τ]
    exact mul_le_mul hn (he j hj) (abs_nonneg _) (norm_nonneg _)
  have hv := h₁.trans (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) hq)
  rw [Submodule.starProjection_orthogonal_val,inner_sub_left] at h₂
  rw [abs_le] at h₂ hv ⊢
  constructor <;> linarith

end LongTails.Proofs.PowerMarginPanel
