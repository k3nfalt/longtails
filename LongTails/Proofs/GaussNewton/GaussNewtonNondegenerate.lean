import LongTails.Proofs.GaussNewton.GaussNewtonStationarity
import LongTails.Proofs.GaussNewton.LowerNDScalar
import LongTails.Proofs.GaussNewton.LowerLift

noncomputable section
namespace GaussNewton.Lower

theorem nondegenerate_lower_bound {L μ f₀ : ℝ} (hL : 0 < L) (hm : 0 < μ)
    (hf : 60*μ/L ≤ f₀) {n m : ℕ} (hm' : 0 < m) (hn : ndLength L μ f₀+m-1 ≤ n) :
    ∃ (F : V n → V m) (J : V n → V n →L[ℝ] V m),
      (∀ x, HasFDerivAt F (J x) x) ∧ (∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) ∧
      (∀ x u, μ*‖u‖^2 ≤ ‖(J x).adjoint u‖^2) ∧
      (∃ z, F z = 0) ∧ ‖F 0‖ = f₀ ∧
      ∀ (q : ℕ → V n), (∀ k, q k ∈ historySpan J q k) →
        ∀ x ∈ historySpan J q (ndLength L μ f₀-1), 17*μ/L ≤ ‖F x‖ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
  let T := ndLength L μ f₀
  have hn' : T+M ≤ n := by simpa [T] using hn
  obtain ⟨R,g,hd,hl,hnd,hinit,⟨z,hz0,hz⟩,hsup,hhide,hfloor⟩ :=
    scalar_nd_witness hL hm hf (n := n) (by omega : T ≤ n)
  let s := Real.sqrt μ
  have hs : s^2 = μ := Real.sq_sqrt hm.le
  let F := liftFun hn' s R
  let J := liftJ hn' s g
  refine ⟨F,J,lift_deriv hn' s hd,lift_lip hn' s hl, ?_, ?_, ?_, ?_⟩
  · intro x u
    rw [← hs]
    exact lift_nd hn' g x (hs ▸ hnd x) (hsup x) u
  · refine ⟨z, ?_⟩
    have htail (i : Fin M) : z (tailIndex hn' i) = 0 :=
      hz0 _ (by dsimp [tailIndex,T]; omega)
    simp [F, liftFun, vectorize, hz, tailMap_apply, htail]
  · have hf' : 0 ≤ f₀ := (by positivity : (0:ℝ) ≤ 60*μ/L).trans hf
    simp [F, liftFun, hinit, abs_of_nonneg hf']
  · intro q hq x hx
    have H := one_coordinate (coordsUntil n T) (coordsUntil_mono n T) q
      (fun k u ↦ (J (q k)).adjoint u) hq (by
        intro k h u j hj hj'
        rw [show (J (q k)).adjoint u = u 0 • g (q k) + (tailMap hn' s).adjoint u from
          liftJ_adjoint hn' s g _ _]
        simp [PiLp.add_apply, PiLp.smul_apply, tailMap_adjoint_first hn' s u j hj',
          hhide k (q k) h j hj hj'])
    exact (hfloor x (H _ hx)).trans ((le_abs_self _).trans (lift_norm_first hn' s R x))

theorem nd_floor_count {L μ f₀ : ℝ} : ⌊L*f₀/(51*μ)⌋₊ ≤ ndLength L μ f₀ :=
  Nat.floor_mono (le_add_of_nonneg_right (by norm_num))

end GaussNewton.Lower
