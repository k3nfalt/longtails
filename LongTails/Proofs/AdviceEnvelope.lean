import LongTails.Proofs.CompactConjugate
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

open scoped Classical

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open scoped RealInnerProductSpace
open Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Model (F : E → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  cv : ConvexOn ℝ univ F
  lip : ∀ x y, F x - F y ≤ M * ‖x - y‖

variable {F H : E → ℝ} {M : ℝ}

def cost (F : E → ℝ) (x y : E) := F y + ‖x - y‖ ^ 2 / 2

def near (F : E → ℝ) (x : E) : E :=
  if h : ∃ u, ∀ y, cost F x u ≤ cost F x y then h.choose else x

def field (F : E → ℝ) (x : E) := x - near F x

def smooth (F : E → ℝ) (x : E) := cost F x (near F x)

lemma near_opt [FiniteDimensional ℝ E] (hf : Model F M) (x y : E) :
    smooth F x ≤ cost F x y := by
  have hM := hf.pos
  have hF : Continuous F := by
    refine (lipschitzWith_iff_dist_le_mul.mpr
      (show ∀ x y, dist (F x) (F y) ≤ ((⟨M, hM.le⟩ : NNReal) : ℝ) * dist x y from ?_)).continuous
    intro a b
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨hf.lip a b, by rw [norm_sub_rev]; exact hf.lip b a⟩
  let D := Metric.closedBall x (2*M)
  have hc : IsCompact D := isCompact_closedBall _ _
  have hx : x ∈ D := Metric.mem_closedBall_self (by positivity)
  have hcont : Continuous (cost F x) := by unfold cost; fun_prop
  obtain ⟨u,_,hu⟩ := hc.exists_isMinOn ⟨x,hx⟩ hcont.continuousOn
  have he : ∃ u, ∀ y, cost F x u ≤ cost F x y := by
    refine ⟨u, fun z => ?_⟩
    by_cases hz : z ∈ D
    · exact hu hz
    · apply (show cost F x u ≤ cost F x x from hu hx).trans
      have hh : 2*M < ‖x - z‖ := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact lt_of_not_ge hz
      simp only [cost, sub_self, norm_zero]
      nlinarith [hf.lip x z]
  simp only [smooth, near, dite_eq_left he]
  exact he.choose_spec y

lemma near_bound [FiniteDimensional ℝ E] (hf : Model F M) (x : E) :
    ‖field F x‖ ≤ 2*M := by
  have h := near_opt hf x x
  simp only [smooth,cost,sub_self,norm_zero] at h
  unfold field
  have := hf.pos
  nlinarith [hf.lip x (near F x)]

lemma supporting [FiniteDimensional ℝ E] (hf : Model F M) (x y : E) :
    F (near F x) + ⟪field F x, y - near F x⟫ ≤ F y := by
  let u := near F x
  let a := ‖y-u‖^2 / 2
  suffices hh : a ≤ F y - F u - ⟪x-u, y-u⟫ + a by
    change F u + ⟪x-u,y-u⟫ ≤ F y
    linarith
  apply CompactConjugate.le_of_unit_limits
  intro t ht ht'
  have hc : F ((1-t) • u + t • y) ≤ (1-t) * F u + t * F y :=
    hf.cv.2 (mem_univ u) (mem_univ y) (sub_nonneg.mpr ht'.le) ht.le (by ring)
  have h : cost F x u ≤ cost F x ((1-t) • u + t • y) := near_opt hf _ _
  unfold cost at h
  rw [show x - ((1-t) • u + t • y) = (x-u) - t • (y-u) by module,
    norm_sub_sq_real (x-u) (t • (y-u)), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right] at h
  apply le_of_mul_le_mul_left _ ht
  dsimp only [a]
  linarith only [h,hc]

lemma quad_lower [FiniteDimensional ℝ E] (hf : Model F M) (x y : E) :
    smooth F x + ⟪field F x, y-x⟫ + ‖field F x - field F y‖^2 / 2 ≤ smooth F y := by
  have he : y-x = (near F y - near F x) + (field F y - field F x) := by
    unfold field; abel
  change F (near F x) + ‖field F x‖^2 / 2 + _ + _ ≤ F (near F y) + ‖field F y‖^2 / 2
  rw [he, inner_add_right, inner_sub_right (field F x) (field F y), real_inner_self_eq_norm_sq,
    norm_sub_sq_real]
  linarith only [supporting hf x (near F y)]

lemma smooth_gradient [FiniteDimensional ℝ E] [CompleteSpace E] (hf : Model F M) (x : E) :
    HasGradientAt (smooth F) (field F x) x := by
  apply CompactConjugate.hasGradientAt_of_quadratic_remainder _ _ _ (1/2)
  intro y
  constructor
  · linarith only [quad_lower hf x y, sq_nonneg ‖field F x - field F y‖]
  · have h := near_opt hf y (near F x)
    change smooth F y ≤ F (near F x) + ‖y-near F x‖^2/2 at h
    rw [show y-near F x = field F x + (y-x) by unfold field; abel, norm_add_sq_real] at h
    change smooth F y - (F (near F x) + ‖field F x‖^2 / 2) - _ ≤ _
    linarith only [h]

lemma field_lip [FiniteDimensional ℝ E] (hf : Model F M) (x y : E) :
    ‖field F x - field F y‖ ≤ ‖x - y‖ := by
  have h := quad_lower hf x y
  have h' := quad_lower hf y x
  rw [norm_sub_rev (field F y)] at h'
  rw [← neg_sub x y, inner_neg_right] at h
  have hi := real_inner_le_norm (field F x - field F y) (x-y)
  rw [inner_sub_left] at hi
  nlinarith only [h,h',hi,norm_nonneg (x-y)]

lemma smooth_convex [FiniteDimensional ℝ E] (hf : Model F M) :
    ConvexOn ℝ univ (smooth F) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have h (u : E) : smooth F z + ⟪field F z, u-z⟫ ≤ smooth F u := by
    linarith only [quad_lower hf z u,sq_nonneg ‖field F z - field F u‖]
  have hs := add_le_add (mul_le_mul_of_nonneg_left (h x) ha)
    (mul_le_mul_of_nonneg_left (h y) hb)
  have he : a • (x-z) + b • (y-z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self _
  have hi := congrArg (fun w => inner ℝ (field F z) w) he
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right] at hi
  change smooth F z ≤ a * smooth F x + b * smooth F y
  linarith only [hs,hi,congrArg (fun t => t * smooth F z) hab]

lemma field_local [FiniteDimensional ℝ E] (hf : Model F M) (hh : Model H M) (x : E)
    (he : ∀ y, ‖x - y‖ ≤ 2*M → F y = H y) : field F x = field H x := by
  have ha := near_opt hh x (near F x)
  unfold smooth cost at ha
  rw [← he _ (near_bound hh x), ← he _ (near_bound hf x)] at ha
  have hb := supporting hf x (near H x)
  have hc : ‖x - near H x‖^2 = ‖field F x‖^2 -
      2 * ⟪field F x, near H x - near F x⟫ + ‖near H x - near F x‖^2 := by
    rw [← norm_sub_sq_real]
    rw [show field F x - (near H x - near F x) = x - near H x by unfold field; abel]
  rw [hc] at ha
  change _ ≤ _ + ‖field F x‖^2 / 2 at ha
  have hh' : ‖near H x - near F x‖ = 0 := by
    nlinarith only [ha,hb]
  rw [field,field,sub_eq_zero.mp (norm_eq_zero.mp hh')]

omit [InnerProductSpace ℝ E] in
lemma smooth_nonneg (hn : ∀ y, 0 ≤ F y) (x : E) : 0 ≤ smooth F x :=
  add_nonneg (hn _) (by positivity)

lemma smooth_zero [FiniteDimensional ℝ E] (hf : Model F M) (hn : ∀ y, 0 ≤ F y)
    (x : E) (hx : F x = 0) : smooth F x = 0 := by
  refine le_antisymm ((near_opt hf x x).trans ?_) (smooth_nonneg hn x)
  simp [cost,hx]

lemma smooth_gap (hf : Model F M) (x : E) :
    F x - M^2 / 2 ≤ smooth F x := by
  unfold smooth cost
  nlinarith only [hf.lip x (near F x), sq_nonneg (M - ‖x - near F x‖)]

end

end LongTails.Proofs.ScheduleAdvice
