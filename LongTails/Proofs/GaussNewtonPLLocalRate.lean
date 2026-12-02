import LongTails.Proofs.GaussNewtonRootDistance

open Set
open scoped Topology

namespace LongTails.Proofs.GaussNewtonPLLocalRate

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace E] [CompleteSpace Y] in
lemma normModel_bound_of_roots (F : E → Y) (J : E → E →L[ℝ] Y) {L β A : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hA : 0 ≤ A)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x p : E)
    (hp : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ p)
    (hroots : ∀ B : ℝ, A < B → ∃ z, F z = 0 ∧ dist x z < B) :
    GaussNewtonWeakConvexity.normModel F J β x p ≤ β * A ^ 2 := by
  have hc : IsClosed {B : ℝ |
      GaussNewtonWeakConvexity.normModel F J β x p ≤ β * B ^ 2} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_id.pow 2))
  have hsub : Ioi A ⊆ {B : ℝ |
      GaussNewtonWeakConvexity.normModel F J β x p ≤ β * B ^ 2} := by
    intro B hB
    obtain ⟨z, hz, hd⟩ := hroots B hB
    have hzB : ‖z - x‖ ≤ B := by
      rw [← dist_eq_norm, dist_comm]
      exact hd.le
    have hsq := sq_le_sq₀ (norm_nonneg (z - x)) (hA.trans hB.le) |>.2 hzB
    exact (GaussNewtonWeakConvexity.normModel_root_comparison F J hL hβ hF hJ x p z hp hz).trans
      (mul_le_mul_of_nonneg_left hsq (hL.trans hβ))
  have ha : A ∈ closure (Ioi A) := by
    simpa only [closure_Ioi, mem_Ici] using (le_refl A)
  exact closure_minimal hsub hc ha

lemma normModel_PL_value (F : E → Y) (J : E → E →L[ℝ] Y) {L μ β : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ : L ≤ β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x p : E)
    (hp : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ p) :
    GaussNewtonWeakConvexity.normModel F J β x p ≤ β / μ * ‖F x‖ ^ 2 := by
  have hb := normModel_bound_of_roots F J hL hβ
    (show 0 ≤ ‖F x‖ / Real.sqrt μ by positivity) hF hJ x p hp
    (fun _ hB ↦ GaussNewtonRootDistance.exists_root_dist_lt F J hL hμ hF hJ hPL x hB)
  calc
    _ ≤ β * (‖F x‖ / Real.sqrt μ) ^ 2 := hb
    _ = β / μ * ‖F x‖ ^ 2 := by rw [div_pow, Real.sq_sqrt hμ.le]; ring

lemma normModel_PL_residual (F : E → Y) (J : E → E →L[ℝ] Y) {L μ β : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ : L ≤ β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x p : E)
    (hp : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ p) :
    ‖F (x + p)‖ ≤ β / μ * ‖F x‖ ^ 2 :=
  (GaussNewtonWeakConvexity.normModel_majorization F J hL hβ hF hJ x p).trans
    (normModel_PL_value F J hL hμ hβ hF hJ hPL x p hp)

end LongTails.Proofs.GaussNewtonPLLocalRate
