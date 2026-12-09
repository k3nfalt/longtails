import LongTails.Proofs.GaussNewton.GaussNewtonStationarity
import LongTails.Proofs.GaussNewton.LowerNDScalar

noncomputable section
namespace GaussNewton.Lower
open InnerProductSpace Set
open scoped Gradient RealInnerProductSpace

def floorLift {n : ℕ} (R : V n → ℝ) (ρ : ℝ) (x : V n) :=
  vectorize (0 : Fin 2) R x + ρ • basisVec (1 : Fin 2)

lemma floorLift_norm_sq {n : ℕ} (R : V n → ℝ) (ρ : ℝ) (x : V n) :
    ‖floorLift R ρ x‖^2 = (R x)^2 + ρ^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [floorLift, vectorize, basisVec, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply]

theorem floor_lower_bound {L μ ρ f₀ : ℝ} (hL : 0 < L) (hm : 0 < μ) (hr : 0 < ρ)
    (hf : ρ < f₀) (hgap : 60*μ/L ≤ Real.sqrt (f₀^2-ρ^2)) :
    let T := ndLength L μ (Real.sqrt (f₀^2-ρ^2))
    ∃ (F : V T → V 2) (J : V T → V T →L[ℝ] V 2),
      (∀ x, HasFDerivAt F (J x) x) ∧ (∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) ∧
      (∀ x, μ*(‖F x‖^2-ρ^2) ≤ ‖(J x).adjoint (F x)‖^2) ∧
      IsLeast (range fun x ↦ ‖F x‖) ρ ∧ ‖F 0‖ = f₀ ∧
      ∀ (q : ℕ → V T), (∀ k, q k ∈ historySpan J q k) →
        ∀ x ∈ historySpan J q (T-1), Real.sqrt (ρ^2+(17*μ/L)^2)-ρ ≤ ‖F x‖-ρ := by
  let T := ndLength L μ (Real.sqrt (f₀^2-ρ^2))
  obtain ⟨R,g,hd,hl,hnd,hinit,⟨z,_,hz⟩,_,hh,hfloor⟩ :=
    scalar_nd_witness hL hm hgap (n := T) le_rfl
  let F := floorLift R ρ
  let J := fun x ↦ rankOne ℝ (basisVec (0 : Fin 2)) (g x)
  have hsq (x : V T) := floorLift_norm_sq R ρ x
  have hzero : ‖F z‖ = ρ := by
    change ‖floorLift R ρ z‖ = ρ
    nlinarith [hsq z, norm_nonneg (floorLift R ρ z), hz]
  have hpos (x : V T) : ρ ≤ ‖F x‖ := by
    change ρ ≤ ‖floorLift R ρ x‖
    nlinarith [hsq x, norm_nonneg (floorLift R ρ x), sq_nonneg (R x)]
  refine ⟨F,J,fun x ↦ (vectorize_deriv (0 : Fin 2) (hd x)).add_const _, vectorize_lipschitz _ hl,
    ?_, ⟨⟨z,hzero⟩, ?_⟩, ?_, ?_⟩
  · intro x
    have hj := vectorize_rows (0 : Fin 2) (g x) (F x)
    change _ ≤ ‖(rankOne ℝ (basisVec (0 : Fin 2)) (g x)).adjoint (F x)‖^2
    rw [hj, norm_smul, mul_pow]
    have h0 : F x 0 = R x := by simp [F, floorLift, vectorize, basisVec, PiLp.add_apply,
      PiLp.smul_apply]
    rw [h0, Real.norm_eq_abs, sq_abs]
    change μ*(‖floorLift R ρ x‖^2-ρ^2) ≤ _
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left (hnd x) (sq_nonneg (R x))]
  · rintro _ ⟨x,rfl⟩
    exact hpos x
  · have hq := hsq 0
    rw [hinit, Real.sq_sqrt (by nlinarith)] at hq
    change ‖floorLift R ρ 0‖ = f₀
    nlinarith [norm_nonneg (floorLift R ρ 0)]
  · intro q hq x hx
    have H := one_coordinate (coordsUntil T T) (coordsUntil_mono T T) q
      (fun k u ↦ (J (q k)).adjoint u) hq (fun k h u ↦ by
        rw [show (J (q k)).adjoint u = u 0 • g (q k) from vectorize_rows _ _ _]
        exact (coordsUntil T T (k+1)).smul_mem _ (hh k _ h))
    have hrx := hfloor x (H _ hx)
    have hp : 0 ≤ 17*μ/L := by positivity
    have hs := Real.sq_sqrt (show 0 ≤ ρ^2+(17*μ/L)^2 by positivity)
    change _ ≤ ‖floorLift R ρ x‖-ρ
    nlinarith [hsq x, sq_le_sq' (by linarith : -(R x) ≤ 17*μ/L) hrx,
      Real.sqrt_nonneg (ρ^2+(17*μ/L)^2), norm_nonneg (floorLift R ρ x)]

theorem scalar_shift {n : ℕ} (g : V n → ℝ) (d : V n → V n) {ρ L μg : ℝ}
    (hρ : 0 < ρ) (hm : 0 < μg) (hd : ∀ x, HasGradientAt g (d x) x)
    (hl : ∀ x y, ‖d x-d y‖ ≤ L*‖x-y‖)
    (hmin : IsLeast (range g) 0) (hpl : ∀ x, 2*μg*g x ≤ ‖d x‖^2) :
    let F := fun x ↦ g x + ρ
    let J := fun x ↦ toDual ℝ (V n) (d x)
    (∀ x, HasFDerivAt F (J x) x) ∧ (∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) ∧
    IsLeast (range fun x ↦ |F x|) ρ ∧ (∀ x, |F x|-ρ = g x) ∧
    (∀ x, μg*ρ*(|F x|^2-ρ^2) ≤ ‖(J x).adjoint (F x)‖^2) ∧
    (∀ x, (F x - ρ, (J x).adjoint 1) = (g x,d x)) ∧
    ∀ (q : ℕ → V n) k, seen (fun i (u : ℝ) ↦ (J (q i)).adjoint u) k =
      Submodule.span ℝ {v | ∃ i < k, d (q i) = v} := by
  dsimp only
  have hadj (x : V n) (u : ℝ) : (toDual ℝ (V n) (d x)).adjoint u = u • d x := by
    change (innerSL ℝ (d x)).adjoint u = _
    rw [ContinuousLinearMap.adjoint_innerSL_apply]
    rfl
  have hg (x : V n) : 0 ≤ g x := hmin.2 ⟨x,rfl⟩
  have hp (x : V n) : 0 ≤ g x+ρ := by linarith [hg x]
  refine ⟨fun x ↦ ((hd x).hasFDerivAt).add_const _, fun x y ↦ by simpa [← map_sub] using hl x y,
    ?_, fun x ↦ by simp [abs_of_nonneg (hp x)], ?_, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := hmin.1
    refine ⟨⟨z,by simp [hz, abs_of_pos hρ]⟩, ?_⟩
    rintro _ ⟨x,rfl⟩
    simpa [abs_of_nonneg (hp x)] using (show ρ ≤ g x+ρ by linarith [hg x])
  · intro x
    rw [hadj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h := mul_le_mul_of_nonneg_left (hpl x) (sq_nonneg (g x+ρ))
    nlinarith [mul_nonneg (mul_nonneg hm.le (sq_nonneg (g x))) (hp x),
      mul_nonneg (mul_nonneg hm.le (sq_nonneg (g x))) hρ.le]
  · intro x
    simp [hadj]
  · intro q k
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,u,rfl⟩
      dsimp only
      rw [hadj]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i,hi,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact Submodule.subset_span ⟨i,hi,1,by simp [hadj]⟩

end GaussNewton.Lower
