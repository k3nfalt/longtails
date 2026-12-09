import LongTails.Proofs.GaussNewton.LowerNDScalar
import LongTails.Proofs.GaussNewton.GaussNewtonNondegenerate

noncomputable section
namespace GaussNewton.Lower
open scoped Gradient
open Finset

theorem chain_contDiff {n : ℕ} (T : ℕ) : ContDiff ℝ 1 (chain (n := n) T) :=
  grad_lip_to_contDiff _ _ (fun x ↦ (chain_deriv T x).differentiableAt.hasGradientAt)
    (by norm_num) (chain_lipschitz T)

theorem elbow_contDiff {n : ℕ} (k : ℕ) : ContDiff ℝ 1 (elbow (n := n) k) :=
  grad_lip_to_contDiff _ _ (fun x ↦ ((elbow_diff k) x).hasGradientAt)
    (by norm_num) (elbow_lipschitz k)

theorem chain_minimum {n T : ℕ} (hn : T ≤ n) :
    IsLeast (Set.range (chain (n := n) T)) (-(3*(T : ℝ))) :=
  ⟨⟨twos n,chain_twos hn⟩, fun _ ⟨x,hx⟩ ↦ hx ▸ (chain_bounds T x).1⟩

lemma coord_pair_sq {n : ℕ} (g : V n) {a b : Fin n} (hab : a ≠ b) :
    (g a)^2+(g b)^2 ≤ ‖g‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin n ↦ (g i)^2)
    (Finset.subset_univ ({a,b} : Finset (Fin n))) (fun _ _ _ ↦ sq_nonneg _)
  simpa [hab] using he

theorem elbow_corner_slope {n k : ℕ} (hn : k+2 ≤ n) (x : V n)
    (hp : 1 ≤ |coord x k|) (hu : 1 ≤ |coord x (k+1)|) :
    Real.sqrt 2 ≤ ‖∇ (elbow k) x‖ := by
  let a : Fin n := ⟨k,by omega⟩
  let b : Fin n := ⟨k+1,by omega⟩
  let u := coord x (k+1)
  let v := coord x (k+2)
  have he : (∇ (elbow k) x) a = -rampSlope u - 2*σ u v := by
    rw [elbow_gradient, chain_gradient]
    simp [a,u,v,D,gate_plateau hp,U,oddSlope,min_eq_right hu]
    ring
  have he' : (∇ (elbow k) x) b = -2*(1-σ u v) := by
    rw [elbow_gradient, chain_gradient]
    simp [b,u,v,W]
  have hlt : a ≠ b := by intro e; have h := congrArg Fin.val e; simp [a,b] at h
  have hsq := coord_pair_sq (∇ (elbow k) x) hlt
  rw [he,he'] at hsq
  have hr := (rampSlope_bounds u).1
  have hs := (σ_bounds u v).1
  have hnrm := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [sq_nonneg (rampSlope u), sq_nonneg (2*σ u v-1),
    mul_nonneg hr hs, Real.sqrt_nonneg 2, norm_nonneg (∇ (elbow k) x)]

theorem nd_implies_zero_floor_pl {n m : ℕ} {F : V n → V m} {J : V n → V n →L[ℝ] V m}
    {μ : ℝ} (hroot : ∃ z, F z=0) (hnd : ∀ x u, μ*‖u‖^2 ≤ ‖(J x).adjoint u‖^2) :
    IsLeast (Set.range fun x ↦ ‖F x‖) 0 ∧ ∀ x, μ*‖F x‖^2 ≤ ‖(J x).adjoint (F x)‖^2 := by
  obtain ⟨z,hz⟩ := hroot
  exact ⟨⟨⟨z,by simp [hz]⟩, fun _ ⟨x,hx⟩ ↦ hx ▸ norm_nonneg (F x)⟩, fun x ↦ hnd x (F x)⟩

end GaussNewton.Lower
