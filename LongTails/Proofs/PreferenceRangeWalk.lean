import LongTails.Proofs.PreferenceRangeGeometry
import LongTails.Proofs.HeavyTailedRademacherInitialization
import Mathlib.Analysis.LocallyConvex.Separation

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PreferenceRangeWalk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma support_on {C : Set E} {f : E → ℝ} {G : NNReal}
    (hf : ConvexOn ℝ C f) (hG : LipschitzOnWith G f C) {x : E} (hx : x ∈ C) :
    ∃ g : E, ∀ z ∈ C, f x + ⟪g, z-x⟫ ≤ f z := by
  let S : Set (E × ℝ) := {w | w.2 < f x - (G:ℝ) * dist w.1 x}
  let T : Set (E × ℝ) := {w | w.1 ∈ C ∧ f w.1 ≤ w.2}
  have hco : ConcaveOn ℝ univ (fun z : E => f x - (G:ℝ) * dist z x) :=
    (concaveOn_const (f x) convex_univ).sub ((convexOn_univ_dist x).smul G.coe_nonneg)
  have hS : Convex ℝ S := by simpa [S] using hco.convex_strict_hypograph
  have hSo : IsOpen S := isOpen_lt continuous_snd
    (continuous_const.sub (continuous_const.mul (continuous_fst.dist continuous_const)))
  have hdis : Disjoint S T := by
    rw [disjoint_left]
    intro w hw ht
    have h := hG.dist_le_mul x hx w.1 ht.1
    rw [Real.dist_eq, dist_comm x w.1] at h
    have hl := (le_abs_self _).trans h
    change w.2 < f x - G * dist w.1 x at hw
    linarith only [hl, hw, ht.2]
  obtain ⟨l, v, hlS, hlT⟩ := geometric_hahn_banach_open hS hSo hf.convex_epigraph hdis
  have hcl : closure (Iio (f x)) ⊆ {t : ℝ | l (x,t) ≤ v} := by
    apply closure_minimal _ (isClosed_le (l.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const)
    intro t ht
    exact (hlS _ (by simpa [S] using ht : (x,t) ∈ S)).le
  rw [closure_Iio] at hcl
  have hxv : l (x, f x) ≤ v := hcl (show f x ∈ Iic (f x) by simp)
  let b := l (0,1)
  have expand (z : E) (a : ℝ) : l (z,a) = l (z,0) + a*b := by
    rw [show (z,a) = (z,0) + a • (0,(1:ℝ)) by simp, map_add, map_smul]
    rfl
  have hb : 0 < b := by
    have h1 := hlS (x, f x-1) (by simp [S])
    have h2 := hlT (x, f x) ⟨hx, le_rfl⟩
    rw [expand] at h1 h2
    linarith
  let a : StrongDual ℝ E := (-b⁻¹) • (l.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let g := (InnerProductSpace.toDual ℝ E).symm a
  have hg (z : E) : ⟪g,z⟫ = -b⁻¹ * l (z,0) := by
    unfold g
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨g, fun z hz => ?_⟩
  have hl := hxv.trans (hlT (z, f z) ⟨hz, le_rfl⟩)
  rw [expand x (f x), expand z (f z)] at hl
  have he : b * ⟪g,z-x⟫ = l (x,0) - l (z,0) := by
    rw [hg, show (z-x,(0:ℝ)) = (z,0)-(x,0) by simp, map_sub]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [hl, he]

omit [CompleteSpace E] in
lemma support_norm {C : Set E} {f : E → ℝ} {x z g : E} {R : ℝ}
    (hz : z ∈ C) (hR : ‖z-x‖ ≤ R)
    (hg : ∀ u ∈ C, f x + ⟪g, u-x⟫ ≤ f u) :
    f x - f z ≤ ‖g‖ * R := by
  have h := (abs_real_inner_le_norm g (z-x)).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  linarith only [hg z hz, (neg_le_abs _).trans h]

section

open OracleTemplate.ZerothOrder

variable {d : ℕ} [NeZero d]
local notation "H" => EuclideanSpace ℝ (Fin d)
local notation "S" => Metric.sphere (0 : H) 1
local notation "Q" => (sphereLaw H : Measure S)

lemma spherical_support_moment {f : H → ℝ} (hf : Continuous f) {g : H}
    (hs : ∀ x ∈ closedBall (0:H) 1, f 0 + ⟪g,x⟫ ≤ f x) :
    ‖g‖^2 / (d:ℝ) ≤ 8 * ∫ u : S, (max (f ((1/2:ℝ) • (u:H)) - f 0) 0)^2 ∂Q := by
  let F := fun u : S => max (f ((1/2:ℝ) • (u:H)) - f 0) 0
  let neg := sphereRotate (LinearIsometryEquiv.neg ℝ : H ≃ₗᵢ[ℝ] H)
  have hneg (u : S) : (neg u : H) = -(u:H) := rfl
  have hnorm (u : S) : (1/2:ℝ) • (u:H) ∈ closedBall (0:H) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp u.property]
    norm_num
  have hpos (u : S) : ⟪g,(u:H)⟫ ≤ 2*F u := by
    have hh := hs _ (hnorm u)
    rw [real_inner_smul_right] at hh
    dsimp [F]
    linarith only [hh,le_max_left (f ((1/2:ℝ) • (u:H)) - f 0) 0]
  have hpoint (u : S) : ⟪g,(u:H)⟫^2 ≤ 4*(F u^2 + F (neg u)^2) := by
    have h := hpos (neg u)
    rw [hneg,inner_neg_right] at h
    rcases le_total 0 ⟪g,(u:H)⟫ with hsign | hsign
    · nlinarith only [sq_le_sq' (by linarith only [hsign,le_max_right (f ((1/2:ℝ) • (u:H))-f 0) 0] :
        -(2*F u) ≤ ⟪g,(u:H)⟫) (hpos u),sq_nonneg (F (neg u))]
    · have hlow : 0 ≤ F (neg u) := le_max_right _ _
      nlinarith only [sq_le_sq' (by linarith only [h]) (by linarith : ⟪g,(u:H)⟫ ≤ 2*F (neg u)),sq_nonneg (F u)]
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hcont : Continuous neg := by
    exact (show Isometry neg from fun u v => (LinearIsometryEquiv.neg ℝ : H ≃ₗᵢ[ℝ] H).isometry _ _).continuous
  have hi (F' : S → ℝ) (hF' : Continuous F') : Integrable F' Q :=
    integrableOn_univ.mp (hF'.continuousOn.integrableOn_compact isCompact_univ)
  have h1 : Integrable (fun u => F u^2) Q := hi _ (hF.pow 2)
  have h2 : Integrable (fun u => F (neg u)^2) Q := hi _ ((hF.comp hcont).pow 2)
  have h := integral_mono (hi _ (by fun_prop)) ((h1.add h2).const_mul 4) hpoint
  change (∫ u:S, ⟪g,(u:H)⟫^2 ∂Q) ≤ ∫ u:S, 4*(F u^2+F (neg u)^2) ∂Q at h
  rw [sphere_projection_second_moment,integral_const_mul,integral_add h1 h2] at h
  have he := sphereLaw_integral_rotate H (LinearIsometryEquiv.neg ℝ) (fun u => F u^2)
  change (∫ u:S, F (neg u)^2 ∂Q) = _ at he
  change _ ≤ 8*(∫ u:S, F u^2 ∂Q)
  linarith only [h,he]

end

end LongTails.Proofs.PreferenceRangeWalk
