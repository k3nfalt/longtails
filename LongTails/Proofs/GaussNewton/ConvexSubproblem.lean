import LongTails.Proofs.GaussNewton.ConvexExamples
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Finset Metric
open scoped RealInnerProductSpace
namespace GaussNewton.ConvexModels
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in

theorem prox_subgradient_iff {m : E → ℝ} {p v : E} {a : ℝ} (ha : 0 ≤ a)
    (hm : ConvexOn ℝ univ m) :
    IsProx m a v p ↔ ∀ z, ⟪v-p,z-p⟫ ≤ a*(m z-m p) := by
  have he (z : E) : ‖z-v‖^2 = ‖z-p‖^2+‖v-p‖^2-2*⟪v-p,z-p⟫ := by
    calc
      _ = ‖(z-p)-(v-p)‖^2 := by congr 2; abel
      _ = _ := by rw [norm_sub_sq_real,real_inner_comm]; ring
  constructor
  · intro hp z
    have h := three_point hm ha hp z
    rw [he z,norm_sub_rev p v] at h
    linarith
  · intro h z
    rw [he z,norm_sub_rev p v]
    linarith [h z,sq_nonneg ‖z-p‖]

theorem scalar_adjoint_row (g : E) (c : ℝ) : (innerSL ℝ g).adjoint c = c • g := by
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,innerSL_apply_apply,Real.inner_apply]

def positiveBall (a : ℝ) : Set (EV ι) := {u | (∀ i, 0 ≤ u i) ∧ ‖u‖ ≤ a}

private theorem positive_upper {u : EV ι} (hu : ∀ i, 0 ≤ u i) (v : EV ι) :
    ⟪v,u⟫ ≤ ‖positivePart v‖*‖u‖ := by
  apply le_trans _ (real_inner_le_norm (positivePart v) u)
  simp only [PiLp.inner_apply,Real.inner_apply]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hu i)

theorem positive_support {a : ℝ} (ha : 0 < a) (v : EV ι) :
    (∀ u ∈ positiveBall a, ⟪v,u⟫ ≤ a*‖positivePart v‖) ∧
    ∃ u ∈ positiveBall a, ⟪v,u⟫ = a*‖positivePart v‖ := by
  refine ⟨fun u hu ↦ (positive_upper hu.1 v).trans (by nlinarith [mul_le_mul_of_nonneg_left hu.2 (norm_nonneg (positivePart v))]),?_⟩
  by_cases hz : ‖positivePart v‖ = 0
  · exact ⟨0,⟨by simp,by simpa using ha.le⟩,by simp [hz]⟩
  have hp := lt_of_le_of_ne (norm_nonneg (positivePart v)) (Ne.symm hz)
  have hinner : ⟪v,positivePart v⟫ = ‖positivePart v‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Real.inner_apply]
    apply sum_congr rfl
    intro i _
    change v i * max (v i) 0 = max (v i) 0 * max (v i) 0
    by_cases h : v i ≤ 0
    · simp [max_eq_right h]
    · simp [max_eq_left (le_of_not_ge h)]
  refine ⟨(a/‖positivePart v‖) • positivePart v,⟨fun i ↦ mul_nonneg (div_nonneg ha.le hp.le) (le_max_right _ _),?_⟩,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (div_nonneg ha.le hp.le),div_mul_cancel₀ _ hz]
  · rw [real_inner_smul_right,hinner]; field_simp

def positiveDual (J : E →L[ℝ] EV ι) (b u : EV ι) : ℝ := ⟪b,u⟫-‖J.adjoint u‖^2/2

private theorem positiveDual_derivative (J : E →L[ℝ] EV ι) (b u : EV ι) :
    HasFDerivAt (positiveDual J b) (innerSL ℝ (b-J (J.adjoint u))) u := by
  have hd := ((innerSL ℝ b).hasFDerivAt (x := u)).sub
    ((J.adjoint.hasFDerivAt (x := u)).norm_sq.const_smul (1/2 : ℝ))
  convert hd using 1
  · funext z
    change ⟪b,z⟫-‖J.adjoint z‖^2/2 = ⟪b,z⟫-1/2*‖J.adjoint z‖^2
    ring
  · ext z
    simp [innerSL_apply_apply,←J.adjoint_inner_right]

private theorem ball_geometry {a : ℝ} (ha : 0 ≤ a) :
    (positiveBall (ι := ι) a).Nonempty ∧ IsCompact (positiveBall (ι := ι) a) ∧ Convex ℝ (positiveBall (ι := ι) a) := by
  have hclosed : IsClosed {u : EV ι | ∀ i, 0 ≤ u i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i))
  refine ⟨⟨0,⟨by simp,by simpa using ha⟩⟩,?_,?_⟩
  · apply (isCompact_closedBall (0 : EV ι) a).of_isClosed_subset
    · exact hclosed.inter (isClosed_le continuous_norm continuous_const)
    · exact fun u hu ↦ by simpa using hu.2
  · intro u hu v hv s t hs ht hst
    refine ⟨fun i ↦ add_nonneg (mul_nonneg hs (hu.1 i)) (mul_nonneg ht (hv.1 i)),?_⟩
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hs,mul_le_mul_of_nonneg_left hv.2 ht]

private theorem dual_linearization (J : E →L[ℝ] EV ι) (b u v : EV ι) :
    positiveDual J b v = positiveDual J b u + ⟪b-J (J.adjoint u),v-u⟫ - ‖J.adjoint (v-u)‖^2/2 := by
  simp only [positiveDual,inner_sub_left,inner_sub_right,map_sub,norm_sub_sq_real,
    ← J.adjoint_inner_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (J.adjoint v) (J.adjoint u)]
  ring

theorem positive_duality (J : E →L[ℝ] EV ι) (b : EV ι) {a : ℝ} (ha : 0 < a) :
    ∃ u ∈ positiveBall a, IsMaxOn (positiveDual J b) (positiveBall a) u ∧
      let d := -J.adjoint u
      let P := fun w ↦ a*‖positivePart (b+J w)‖+‖w‖^2/2
      P d = positiveDual J b u ∧ IsMinOn P univ d ∧
      ∃ ν : ℝ, 0 ≤ ν ∧ ν ≤ ‖positivePart b‖/a ∧ ν*(a-‖u‖) = 0 ∧
        IsMaxOn (fun v ↦ positiveDual J b v-ν/2*‖v‖^2) {v | ∀ i, 0 ≤ v i} u := by
  obtain ⟨hne,hcomp,hconv⟩ := ball_geometry (ι := ι) ha.le
  have hc : Continuous (positiveDual J b) := by unfold positiveDual; fun_prop
  obtain ⟨u,hu,hm⟩ := hcomp.exists_isMaxOn hne hc.continuousOn
  let v := b-J (J.adjoint u)
  let n := ‖positivePart v‖
  have hn : 0 ≤ n := norm_nonneg _
  have hlin (w : EV ι) (hw : w ∈ positiveBall a) : ⟪v,w⟫ ≤ ⟪v,u⟫ := by
    have he := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos (positiveDual_derivative J b u).hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hu hw))
    change ⟪v,w-u⟫ ≤ 0 at he
    rw [inner_sub_right] at he
    linarith
  have hs := positive_support ha v
  obtain ⟨w,hw,hh⟩ := hs.2
  have hsupp : ⟪v,u⟫ = a*n := le_antisymm (hs.1 u hu) (hh ▸ hlin w hw)
  have hcomp' : n*(a-‖u‖) = 0 := by
    have hl := positive_upper hu.1 v
    change ⟪v,u⟫ ≤ n*‖u‖ at hl
    nlinarith only [hl,hsupp,mul_nonneg hn (sub_nonneg.mpr hu.2)]
  have hg : ⟪v,u⟫ = ⟪b,u⟫-‖J.adjoint u‖^2 := by
    dsimp only [v]
    rw [inner_sub_left,← J.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have heq : a*‖positivePart (b+J (-J.adjoint u))‖+‖-J.adjoint u‖^2/2 = positiveDual J b u := by
    rw [map_neg,←sub_eq_add_neg,norm_neg]
    change a*n+_ = _
    unfold positiveDual
    linarith
  refine ⟨u,hu,hm,heq,?_,n/a,div_nonneg hn ha.le,?_,?_,?_⟩
  · intro z _
    change a*‖positivePart (b+J (-J.adjoint u))‖+‖-J.adjoint u‖^2/2 ≤ _
    rw [heq]
    have h := (positive_support ha (b+J z)).1 u hu
    rw [inner_add_left, ← J.adjoint_inner_right] at h
    have hnorm := norm_add_sq_real z (J.adjoint u)
    unfold positiveDual
    change _ ≤ a*‖positivePart (b+J z)‖+‖z‖^2/2
    nlinarith [sq_nonneg ‖z+J.adjoint u‖]
  · apply div_le_div_of_nonneg_right _ ha.le
    have hb := (positive_support ha b).1 u hu
    apply le_of_mul_le_mul_left (a := a) _ ha
    linarith [sq_nonneg ‖J.adjoint u‖]
  · rw [div_mul_eq_mul_div,hcomp',zero_div]
  · intro z hz
    change positiveDual J b z-n/a/2*‖z‖^2 ≤ positiveDual J b u-n/a/2*‖u‖^2
    rw [dual_linearization J b u z]
    change positiveDual J b u+⟪v,z-u⟫-‖J.adjoint (z-u)‖^2/2-_ ≤ _
    rw [inner_sub_right,hsupp]
    have hb := positive_upper hz v
    change ⟪v,z⟫ ≤ n*‖z‖ at hb
    by_cases hnz : n = 0
    · simp [hnz] at hb ⊢
      linarith [sq_nonneg ‖J.adjoint z-J.adjoint u‖]
    · have hnorm : ‖u‖ = a := by
        have hh := (mul_eq_zero.mp hcomp').resolve_left hnz
        linarith
      rw [hnorm]
      apply (mul_le_mul_iff_right₀ (show 0 < 2*a by positivity)).mp
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.le),
        mul_nonneg hn (sq_nonneg (‖z‖-a)),mul_nonneg ha.le (sq_nonneg ‖J.adjoint (z-u)‖)]

theorem nnls_identity (J : E →L[ℝ] EV ι) (b u : EV ι) {ν : ℝ} (hν : 0 < ν) :
    ‖J.adjoint u‖^2+‖Real.sqrt ν • u-(Real.sqrt ν)⁻¹ • b‖^2 =
      ‖b‖^2/ν-2*(positiveDual J b u-ν/2*‖u‖^2) := by
  have hs := Real.sqrt_pos.mpr hν
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_of_nonneg hs.le,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),real_inner_comm]
  unfold positiveDual
  field_simp
  ring_nf
  rw [show Real.sqrt ν ^ 4 = ν^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hν.le]]
  rw [Real.sq_sqrt hν.le]
  ring

omit [CompleteSpace E] in

theorem single_inequality_prox (g : E) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    let K := ‖g‖^2
    let t := if K = 0 then (if 0 < b then a else 0) else min a (max 0 (b/K))
    let d := (-t) • g
    IsMinOn (fun z ↦ a*max (b+⟪g,z⟫) 0+‖z‖^2/2) univ d ∧
      IsMaxOn (fun s ↦ s*b-s^2*K/2) (Icc 0 a) t := by
  let K := ‖g‖^2
  let t := if K = 0 then (if 0 < b then a else 0) else min a (max 0 (b/K))
  have ht : 0 ≤ t ∧ t ≤ a ∧ t*(b-t*K) = a*max (b-t*K) 0 := by
    by_cases hK : K = 0
    · by_cases hb : 0 < b
      · simp [t,hK,hb,ha.le,max_eq_left hb.le]
      · simp [t,hK,hb,ha.le,max_eq_right (le_of_not_gt hb)]
    have hK' : 0 < K := lt_of_le_of_ne (sq_nonneg ‖g‖) (Ne.symm hK)
    by_cases hb : b ≤ 0
    · have ht : t = 0 := by simp [t,hK,max_eq_left (div_nonpos_of_nonpos_of_nonneg hb hK'.le),ha.le]
      simp [ht,ha.le,max_eq_right hb]
    by_cases hclip : a ≤ b/K
    · have ht : t = a := by simp [t,hK,max_eq_right (ha.le.trans hclip),min_eq_left hclip]
      have hv := (le_div_iff₀ hK').mp hclip
      simp [ht,ha.le,max_eq_left (sub_nonneg.mpr hv)]
    · have ht : t = b/K := by
        simp [t,hK,max_eq_right (div_nonneg (le_of_not_ge hb) hK'.le),min_eq_right (le_of_not_ge hclip)]
      simp [ht,hK,div_nonneg (le_of_not_ge hb) hK'.le,(le_of_not_ge hclip : b/K ≤ a)]
  have support (s z : ℝ) (hs : s ∈ Icc 0 a) : s*z ≤ a*max z 0 := by
    by_cases hz : 0 ≤ z
    · rw [max_eq_left hz]; exact mul_le_mul_of_nonneg_right hs.2 hz
    · rw [max_eq_right (le_of_not_ge hz),mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge hz)
  have he : a*max (b+⟪g,(-t) • g⟫) 0+‖(-t) • g‖^2/2 = t*b-t^2*K/2 := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1]
    change a*max (b+ -t*K) 0 + (t*‖g‖)^2/2 = _
    rw [neg_mul,← sub_eq_add_neg,← ht.2.2]
    dsimp [K]; ring
  constructor
  · intro z _
    change a*max (b+⟪g,(-t) • g⟫) 0+‖(-t) • g‖^2/2 ≤ _
    rw [he]
    have hh := support t (b+⟪g,z⟫) ⟨ht.1,ht.2.1⟩
    have hs := norm_add_sq_real z (t • g)
    rw [real_inner_smul_right,real_inner_comm g z,norm_smul,Real.norm_of_nonneg ht.1] at hs
    change _ ≤ a*max (b+⟪g,z⟫) 0+‖z‖^2/2
    dsimp only [K]
    nlinarith [sq_nonneg ‖z+t • g‖]
  · intro s hs
    have hh := support s (b-t*K) hs
    rw [← ht.2.2] at hh
    change s*b-s^2*K/2 ≤ t*b-t^2*K/2
    nlinarith only [hh,mul_nonneg (sq_nonneg (s-t)) (show 0 ≤ K from sq_nonneg _)]

theorem nnls_cutoff_gap (J : E →L[ℝ] EV ι) (b u : EV ι) {ν a : ℝ} (hν : 0 < ν)
    (hfeas : u ∈ positiveBall a)
    (hm : IsMaxOn (fun z ↦ positiveDual J b z-ν/2*‖z‖^2) {z | ∀ i, 0 ≤ z i} u) :
    let d := -J.adjoint u
    let gap := a*‖positivePart (b+J d)‖+‖d‖^2/2-positiveDual J b u
    gap = ν*‖u‖*(a-‖u‖) ∧ 0 ≤ gap ∧ gap ≤ ν*a^2/4 := by
  let v := b-J (J.adjoint u)
  let s := v-ν • u
  let C : Set (EV ι) := {z | ∀ i, 0 ≤ z i}
  have cv : Convex ℝ C := fun _ hx _ hy _ _ hx' hy' _ i ↦
    add_nonneg (mul_nonneg hx' (hx i)) (mul_nonneg hy' (hy i))
  have hd : HasFDerivAt (fun z ↦ positiveDual J b z-ν/2*‖z‖^2) (innerSL ℝ s) u := by
    have hd := (positiveDual_derivative J b u).sub
      ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_smul (ν/2))
    have heq : innerSL ℝ s = innerSL ℝ v-(ν/2) • (2 • innerSL ℝ u) := by
      ext z
      simp [s,innerSL_apply_apply]
      ring
    rw [heq]
    exact hd
  have lin (w : EV ι) (hw : w ∈ C) : ⟪s,w⟫ ≤ ⟪s,u⟫ := by
    have he := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (cv.segment_subset hfeas.1 hw))
    change ⟪s,w-u⟫ ≤ 0 at he
    rw [inner_sub_right] at he
    linarith
  have hs : ⟪s,u⟫ = 0 := by
    have z := lin 0 (by intro i; simp)
    have d := lin (u+u) (fun i ↦ add_nonneg (hfeas.1 i) (hfeas.1 i))
    rw [inner_zero_right] at z
    rw [inner_add_right] at d
    linarith
  have heq : ⟪v,u⟫ = ν*‖u‖^2 := by
    change ⟪v-ν • u,u⟫ = 0 at hs
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hs
    linarith
  have hnorm : ‖positivePart v‖ = ν*‖u‖ := by
    obtain ⟨w,hw,hatt⟩ := (positive_support zero_lt_one v).2
    have h := lin w hw.1
    change ⟪v-ν • u,w⟫ ≤ _ at h
    rw [hs,inner_sub_left,real_inner_smul_left] at h
    rw [one_mul] at hatt
    have hwu := (real_inner_le_norm u w).trans (by simpa using
      (mul_le_mul_of_nonneg_left hw.2 (norm_nonneg u)))
    refine le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hwu hν.le]) ?_
    by_cases hu : ‖u‖ = 0
    · simp [hu]
    have hh := positive_upper hfeas.1 v
    rw [heq,pow_two,←mul_assoc] at hh
    exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
  have hg : ⟪v,u⟫ = ⟪b,u⟫-‖J.adjoint u‖^2 := by
    dsimp only [v]
    rw [inner_sub_left,←J.adjoint_inner_right,real_inner_self_eq_norm_sq]
  dsimp only
  simp only [map_neg,← sub_eq_add_neg,norm_neg]
  change (a*‖positivePart v‖+‖J.adjoint u‖^2/2-positiveDual J b u = _) ∧ _
  have hgap : a*‖positivePart v‖+‖J.adjoint u‖^2/2-positiveDual J b u = ν*‖u‖*(a-‖u‖) := by
    unfold positiveDual
    rw [hnorm]
    nlinarith only [heq,hg]
  refine ⟨hgap,?_,?_⟩
  · rw [hgap]
    exact mul_nonneg (mul_nonneg hν.le (norm_nonneg _)) (sub_nonneg.mpr hfeas.2)
  · rw [hgap]
    nlinarith only [mul_nonneg hν.le (sq_nonneg (a-2*‖u‖))]

omit [CompleteSpace E] in

theorem feasible_zero_prox (J : E →L[ℝ] EV ι) {b : EV ι} {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ i, b i ≤ 0) : IsMinOn (fun d ↦ a*‖positivePart (b+J d)‖+‖d‖^2/2) univ 0 := by
  intro d _
  change a*‖positivePart (b+J 0)‖+‖(0:E)‖^2/2 ≤ a*‖positivePart (b+J d)‖+‖d‖^2/2
  simp [((positiveNorm_zero b).mpr hb)]
  positivity

end
end GaussNewton.ConvexModels
