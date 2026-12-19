import LongTails.Proofs.ComponentHessianLocalization
import LongTails.Proofs.SymmetricThirdOrderRound

namespace LongTails.Proofs.NestedComponentBump

open scoped RealInnerProductSpace Topology
open RelativeHessianCutoffSpatial ComponentHessianLocalization ThirdOrderAffineCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def bump (r : ℝ) (c a x : E) : ℝ := value r (x-c) * ⟪a, x-c⟫

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma bump_smooth (r : ℝ) (c a : E) : ContDiff ℝ 3 (bump r c a) :=
  ((smooth r).mul (innerSL ℝ a).contDiff).comp (contDiff_id.sub contDiff_const)

variable {r : ℝ} {c a x : E}

lemma outside (hr : 0 < r) (c a : E) (hx : 2*r < ‖x-c‖) :
    bump r c a =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [((continuous_id.sub (continuous_const (y := c))).norm.continuousAt
    (x := x)).eventually (lt_mem_nhds hx)] with y hy
  simp only [bump, (outside_jets hr (y-c) (le_of_lt hy)).1, zero_mul]

lemma inside (hr : 0 < r) (c a : E) (hx : ‖x-c‖ < r) :
    bump r c a =ᶠ[𝓝 x] fun y => ⟪a, y-c⟫ := by
  filter_upwards [((continuous_id.sub (continuous_const (y := c))).norm.continuousAt
    (x := x)).eventually (gt_mem_nhds hx)] with y hy
  simp only [bump, (inside_jets hr (y-c) (le_of_lt hy)).1, one_mul]

omit [FiniteDimensional ℝ E] in
lemma linear_grad (a : E) : gradient (fun x => ⟪a,x⟫) = fun _ => a := by
  funext y
  have h : HasGradientAt (fun x => ⟪a,x⟫) a y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ a).hasFDerivAt
  exact h.gradient

lemma flat (hr : 0 < r) (a : E) (hx : ‖x-c‖ < r) :
    gradient (bump r c a) x = a ∧ fderiv ℝ (gradient (bump r c a)) x = 0 ∧
    fderiv ℝ (fderiv ℝ (gradient (bump r c a))) x = 0 := by
  obtain ⟨_, hg, hH, ht⟩ := local_jets_eq (inside hr c a hx)
  have he : gradient (fun y => ⟪a,y-c⟫) = fun _ => a := by
    rw [SymmetricThirdOrderRound.gradient_translate (fun z => ⟪a,z⟫), linear_grad]
  simp [hg, hH, ht, he]

lemma third (hr : 0 < r) (c a x u : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (bump r c a))) x u‖ ≤ 2^35 * ‖a‖ / r^2 * ‖u‖ := by
  by_cases hx : ‖x-c‖ ≤ 2*r
  · let g := fun z => ⟪a,z⟫
    have hg : ContDiff ℝ 3 g := (innerSL ℝ a).contDiff
    have h := product_direction_bound (smooth r) hg (x-c) u
    have hz : fderiv ℝ (gradient g) = fun _ => 0 := by
      unfold g
      rw [linear_grad]
      funext z
      simp
    change ‖fderiv ℝ (fderiv ℝ (gradient
      (fun y => (fun z => value r z * g z) (y-c)))) x u‖ ≤ _
    rw [SymmetricThirdOrderRound.third_translate (fun z => value r z * g z) c x]
    refine h.trans ?_
    rw [hz, show gradient g = fun _ => a from linear_grad a]
    simp
    have hval : |g (x-c)| ≤ ‖a‖ * (2*r) :=
      (abs_real_inner_le_norm a _).trans (by gcongr)
    obtain ⟨_, hH, hT⟩ := RelativeHessianCutoffBounds.bounds hr (x-c)
    calc
      _ ≤ (‖a‖ * (2*r) * (2^32 / r^3) + 3 * ‖a‖ * (2^32 / r^2)) * ‖u‖ := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg u)]
  · have h := (local_jets_eq (outside hr c a (lt_of_not_ge hx))).2.2.2
    rw [h]
    simp
    positivity

lemma curvature (hr : 0 < r) (c a x : E) :
    ‖fderiv ℝ (gradient (bump r c a)) x‖ ≤ 2^36 * ‖a‖ / r := by
  by_cases hx : ‖x-c‖ ≤ 2*r
  · have h := segment_bound (bump_smooth r c a) x c (fun z => third hr c a z (x-c))
    rw [(flat hr a (show ‖c-c‖ < r by simpa)).2.1, sub_zero] at h
    calc
      _ ≤ _ := h
      _ ≤ 2^35 * ‖a‖ / r^2 * (2*r) := by gcongr
      _ = _ := by field_simp
  · rw [(local_jets_eq (outside hr c a (lt_of_not_ge hx))).2.2.1]
    simp
    positivity

end LongTails.Proofs.NestedComponentBump
