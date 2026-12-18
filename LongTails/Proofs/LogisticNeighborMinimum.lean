import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace LongTails.Proofs.LogisticNeighbor

open Filter Topology

lemma local_hit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} (hf : Differentiable ℝ F) {x y : E} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ᶠ z in 𝓝 x, c*‖z-x‖ ≤ ‖F z-F x‖)
    (hmin : IsLocalMin (fun z => ‖F z-y‖) x) : F x = y := by
  have D := (hf x).hasFDerivAt
  have lower (v : E) : c*‖v‖ ≤ ‖fderiv ℝ F x v‖ := by
    have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
      have h : Continuous (fun t : ℝ => x+t • v) := continuous_const.add (continuous_id.smul continuous_const)
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto (D.hasLineDerivAt v).tendsto_slope_zero_right.norm
    filter_upwards [ht.eventually hsep, self_mem_nhdsWithin] with t h hp
    have pos : 0 < t := hp
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at h
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,le_inv_mul_iff₀ pos]
    rwa [mul_left_comm]
  have inj : Function.Injective (fderiv ℝ F x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra ne
    have h := lower v
    rw [show fderiv ℝ F x v = 0 from hv,norm_zero] at h
    exact (mul_pos hc (norm_pos_iff.mpr ne)).not_ge h
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj (F x-y)
  have hsq : IsLocalMin (fun z => ‖F z-y‖^2) x :=
    hmin.mono fun z hz => pow_le_pow_left₀ (norm_nonneg _) hz 2
  have eq := D.sub_const y |>.norm_sq
  have h := DFunLike.congr_fun (hsq.hasFDerivAt_eq_zero eq) v
  change fderiv ℝ F x v = F x-y at hv
  change (2:ℕ) • inner ℝ (F x-y) (fderiv ℝ F x v) = 0 at h
  rw [hv,real_inner_self_eq_norm_sq] at h
  simpa [sub_eq_zero] using h

end LongTails.Proofs.LogisticNeighbor
