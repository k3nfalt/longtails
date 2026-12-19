import LongTails.Proofs.NestedComponentBump
import LongTails.Proofs.ComponentHessianFamily

namespace LongTails.Proofs.NestedComponentGeometry

open scoped RealInnerProductSpace Topology
open NestedComponentBump ThirdOrderAffineCalculus FullGeneralizedSmoothZeroQuery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {n : ℕ}

noncomputable def scale (n : ℕ) (μ H : ℝ) := μ * Real.sqrt n / H
noncomputable def shrink (B r : ℝ) := r^2 / (2^48 * B)

structure Ready (μ H : ℝ) (c : E) (r : ℝ) (f : Fin n → E → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 3 (f i)
  bounds : ∀ x, ∃ j : Fin n, ∀ i,
    (i ≠ j → fderiv ℝ (gradient (f i)) x = (2*μ) • ContinuousLinearMap.id ℝ E) ∧
    ‖fderiv ℝ (gradient (f i)) x - (2*μ) • ContinuousLinearMap.id ℝ E‖ ≤ n*μ ∧
    ∀ u, ‖fderiv ℝ (fderiv ℝ (gradient (f i))) x u‖ ≤ Real.sqrt n * H / 2 * ‖u‖
  core : ∀ x, ‖x-c‖ < 3*r →
    (∑ i, gradient (f i) x) = ((n : ℝ) * (2*μ)) • (x-c) ∧
    ∀ i, fderiv ℝ (gradient (f i)) x = (2*μ) • ContinuousLinearMap.id ℝ E ∧
      fderiv ℝ (fderiv ℝ (gradient (f i))) x = 0

variable {μ H r : ℝ} {c z : E} {f : Fin n → E → ℝ}

omit [FiniteDimensional ℝ E] in
lemma quad_hessian (m : ℝ) (x : E) :
    fderiv ℝ (gradient (quadratic m 0)) x = m • ContinuousLinearMap.id ℝ E := by
  rw [show gradient (quadratic m (0 : E)) = fun y => m • y from
    funext (RelativeHessianGuard.quadratic_gradient m)]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul m).fderiv

omit [FiniteDimensional ℝ E] in
lemma start (hn : 0 < n) (hm : 0 < μ) (hH : 0 < H) (r : ℝ) :
    Ready μ H (0 : E) r (fun _ : Fin n => quadratic (2*μ) 0) := by
  refine ⟨fun _ => RelativeHessianGuard.quadratic_smooth _, fun x => ⟨⟨0,hn⟩, fun i => ?_⟩,
    fun x _ => ?_⟩
  · rw [quad_hessian, RelativeHessianGuard.quadratic_third, sub_self, norm_zero]
    exact ⟨fun _ => rfl, by positivity, fun u => by simp; positivity⟩
  · simp only [RelativeHessianGuard.quadratic_gradient, quad_hessian,
      RelativeHessianGuard.quadratic_third, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, mul_smul, Nat.cast_smul_eq_nsmul]
    simp

lemma shrink_bounds {B : ℝ} (hr : 0 < r) (h : r ≤ B) :
    0 < shrink B r ∧ 32 * shrink B r ≤ r := by
  have hB := hr.trans_le h
  unfold shrink
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

noncomputable def moved (f : Fin n → E → ℝ) (μ r : ℝ) (c z : E) (j i : Fin n) (x : E) :=
  f i x + bump r c (if i = j then ((n : ℝ)*(2*μ)) • (c-z) else 0) x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma unchanged (f : Fin n → E → ℝ) (μ r : ℝ) (c z : E) {j i : Fin n} (h : i ≠ j) :
    moved f μ r c z j i = f i := by
  funext x
  simp [moved, h, bump]

lemma move (h : Ready μ H c r f) (hm : 0 < μ) (hH : 0 < H)
    (hr : 0 < r) (hrB : r ≤ scale n μ H) (j : Fin n)
    (hz : ‖z-c‖ = 8 * shrink (scale n μ H) r) :
    Ready μ H z (shrink (scale n μ H) r) (moved f μ r c z j) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hs := Real.sqrt_pos.mpr hn
  have hd := shrink_bounds hr hrB
  let a := fun i : Fin n => if i = j then ((n : ℝ)*(2*μ)) • (c-z) else (0 : E)
  have ha (i) : ‖a i‖ ≤ Real.sqrt n * H * r^2 / 2^40 := by
    unfold a
    split
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, hz]
      unfold shrink scale
      field_simp
      nlinarith [Real.sq_sqrt hn.le]
    · rw [norm_zero]; positivity
  have hg (i x) : gradient (moved f μ r c z j i) x =
      gradient (f i) x + gradient (bump r c (a i)) x := by
    simpa only [one_mul, one_smul] using! combination_gradient
      (h.smooth i) (bump_smooth r c (a i)) 1 1 x
  have hq (i x) : fderiv ℝ (gradient (moved f μ r c z j i)) x =
      fderiv ℝ (gradient (f i)) x + fderiv ℝ (gradient (bump r c (a i))) x := by
    simpa only [one_mul, one_smul] using! combination_hessian
      (h.smooth i) (bump_smooth r c (a i)) 1 1 x
  have ht (i x) : fderiv ℝ (fderiv ℝ (gradient (moved f μ r c z j i))) x =
      fderiv ℝ (fderiv ℝ (gradient (f i))) x +
        fderiv ℝ (fderiv ℝ (gradient (bump r c (a i)))) x := by
    simpa only [one_mul, one_smul] using! combination_third
      (h.smooth i) (bump_smooth r c (a i)) 1 1 x
  refine ⟨fun i => (h.smooth i).add (bump_smooth r c (a i)), fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : ‖x-c‖ < 3*r
    · refine ⟨j, fun i => ?_⟩
      have hi := (h.core x hx).2 i
      refine ⟨fun hij => by rw [unchanged f μ r c z hij, hi.1], ?_, fun u => ?_⟩
      · rw [hq, hi.1, add_sub_cancel_left]
        have hb : Real.sqrt n * H * r ≤ n*μ := by
          calc
            _ ≤ Real.sqrt n * H * scale n μ H := by gcongr
            _ = _ := by unfold scale; field_simp; nlinarith [Real.sq_sqrt hn.le]
        calc
          _ ≤ _ := curvature hr c (a i) x
          _ ≤ 2^36 * (Real.sqrt n * H * r^2 / 2^40) / r := by gcongr; exact ha i
          _ ≤ Real.sqrt n * H * r := by field_simp; norm_num
          _ ≤ _ := hb
      · rw [ht, hi.2, zero_add]
        refine (third hr c (a i) x u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        calc
          _ ≤ 2^35 * (Real.sqrt n * H * r^2 / 2^40) / r^2 := by gcongr; exact ha i
          _ ≤ _ := by field_simp; norm_num
    · obtain ⟨l, hl⟩ := h.bounds x
      refine ⟨l, fun i => ?_⟩
      have he : moved f μ r c z j i =ᶠ[𝓝 x] f i := by
        filter_upwards [outside hr c (a i) (show 2*r < ‖x-c‖ by linarith)] with y hy
        exact (congrArg (f i y + ·) hy).trans (add_zero _)
      rw [he.gradient.fderiv.fderiv_eq, he.gradient.fderiv_eq]
      exact hl i
  · have hxc : ‖x-c‖ < r := by linarith [show ‖x-c‖ ≤ ‖x-z‖ + ‖z-c‖ by simpa only [dist_eq_norm] using dist_triangle x z c, hd.2]
    have hi := h.core x (by linarith)
    have hf := fun i => flat hr (a i) hxc
    constructor
    · simp only [hg, Finset.sum_add_distrib, hi.1, fun i => (hf i).1]
      simp only [a, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← smul_add]
      congr 1
      abel
    · intro i
      rw [ht, hq, (hi.2 i).1, (hi.2 i).2, (hf i).2.1, (hf i).2.2, add_zero, add_zero]
      exact ⟨rfl, rfl⟩

end LongTails.Proofs.NestedComponentGeometry
