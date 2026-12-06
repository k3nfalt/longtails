import LongTails.Proofs.GaussNewtonStationarity
import LongTails.Proofs.GaussNewtonDualRates
import LongTails.Proofs.GaussNewtonWoodbury
import LongTails.Proofs.GaussNewtonPerspective
import LongTails.Proofs.UndampedGaussNewtonCycle

open Set
open scoped RealInnerProductSpace Topology
open LongTails.Proofs GaussNewtonWeakConvexity GaussNewtonThreeSquaresPL GaussNewtonWoodbury

namespace GaussNewton.Upper

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in

theorem models_majorize (F : E → Y) (J : E → E →L[ℝ] Y) {L β : ℝ} (hL : 0 ≤ L)
    (hb : L ≤ β) (hF : ∀ y, HasFDerivAt F (J y) y)
    (hJ : ∀ y z, ‖J y - J z‖ ≤ L * ‖y-z‖) (x h : E) (hf : 0 < ‖F x‖) :
    ‖F (x+h)‖ ≤ normModel F J β x h ∧
    normModel F J β x h ≤ upperModel F J (β*‖F x‖) x h ∧
    upperModel F J (β*‖F x‖) x h - normModel F J β x h =
      (‖F x‖-‖F x+J x h‖)^2/(2*‖F x‖) := by
  have he : upperModel F J (β*‖F x‖) x h - normModel F J β x h =
      (‖F x‖-‖F x+J x h‖)^2/(2*‖F x‖) := by
    unfold upperModel squaredModel normModel
    field_simp; ring
  exact ⟨normModel_majorization F J hL hb hF hJ x h,
    sub_nonneg.mp (he.symm ▸ (by positivity)), he⟩

theorem minimizer_in_range (A : E →L[ℝ] Y) (g : Y → ℝ) {β : ℝ} (hβ : 0 < β) (v h : E)
    (hm : IsMinOn (fun u ↦ g (A u) + β/2*‖u-v‖^2) univ h) : h-v ∈ A.adjoint.range := by
  let K := A.ker
  let p := K.starProjection (h-v)
  have hpk : p ∈ A.ker := (K.orthogonalProjectionOnto (h-v)).2
  have hp0 : A p = 0 := hpk
  have hm' := hm (mem_univ (h-p))
  change g (A h) + β/2*‖h-v‖^2 ≤ g (A (h-p)) + β/2*‖h-p-v‖^2 at hm'
  rw [map_sub, hp0, sub_zero, sub_right_comm] at hm'
  have hpy := K.norm_sq_eq_add_norm_sq_starProjection (h-v)
  rw [K.starProjection_orthogonal_val] at hpy
  change ‖h-v‖^2 = ‖p‖^2 + ‖h-v-p‖^2 at hpy
  have hpz : p = 0 := by
    apply norm_eq_zero.mp
    by_contra hn
    nlinarith [mul_pos hβ (sq_pos_of_ne_zero hn), congrArg (β * ·) hpy]
  have horth := K.sub_starProjection_mem_orthogonal (h-v)
  change h-v-p ∈ Kᗮ at horth
  rw [hpz, sub_zero] at horth
  have he : Kᗮ = A.adjoint.range := A.orthogonal_ker.trans
    A.adjoint.range.closed_of_finiteDimensional.submodule_topologicalClosure_eq
  rw [← he]
  exact horth

theorem three_model_decrease (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E) {β : ℝ}
    (hβ : 0 < β) (hf : 0 < ‖F x‖) (hm : IsMinOn (squaredModel F J (β*‖F x‖) x) univ h) :
    let w := solve (J x).adjoint (mul_pos hβ hf) (F x)
    let drop := ‖F x‖ - upperModel F J (β*‖F x‖) x h
    h = step (J x) (mul_pos hβ hf) (F x) ∧
    drop = ⟪J x ((J x).adjoint w), F x⟫ / (2*‖F x‖) ∧ β/2*‖h‖^2 ≤ drop := by
  let A := J x
  let r := F x
  let damping := β*‖r‖
  have hdamping : 0 < damping := mul_pos hβ hf
  let w := solve A.adjoint hdamping r
  have hstep : h = step A hdamping r := by
    apply step_unique A hdamping r h
    intro v hv
    have hh := hm (mem_univ v)
    change ‖r+A h‖^2+damping*‖h‖^2 ≤ ‖r+A v‖^2+damping*‖v‖^2 at hh
    change ‖r+A h‖^2/2+damping/2*‖h‖^2 ≤ ‖r+A v‖^2/2+damping/2*‖v‖^2
    linarith
  have hres : r+A h = r-A (A.adjoint w) := by rw [hstep]; simp [step,w,sub_eq_add_neg]
  have heng := GaussNewtonDualRates.squaredModel_energy F J damping x h hm
  change squaredModel F J damping x h = ⟪r+A h,r⟫ at heng
  rw [hres, inner_sub_left, real_inner_self_eq_norm_sq] at heng
  have hstrong := OracleTemplate.Composite.strong_minimum_bound (squaredModel_strong F J damping x) hm 0
  simp [squaredModel] at hstrong
  refine ⟨hstep, ?_, ?_⟩
  · change ‖r‖ - (‖r‖^2+squaredModel F J damping x h)/(2*‖r‖) = ⟪A (A.adjoint w),r⟫/(2*‖r‖)
    rw [heng]
    field_simp [show ‖r‖ ≠ 0 from hf.ne']; ring
  · change β/2*‖h‖^2 ≤ ‖r‖-(‖r‖^2+squaredModel F J damping x h)/(2*‖r‖)
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 2*‖r‖)]
    unfold squaredModel
    dsimp [r,damping] at *
    linarith

theorem measures_order (F : E → Y) (J : E → E →L[ℝ] Y) (x hn ht : E) {β : ℝ}
    (hβ : 0 < β) (hf : 0 < ‖F x‖) (hm : IsMinOn (normModel F J β x) univ hn)
    (htm : IsMinOn (squaredModel F J (β*‖F x‖) x) univ ht) :
    β*‖ht‖ ≤ β*‖hn‖ ∧ β*‖hn‖ ≤ ‖(J x).adjoint (F x)‖ / ‖F x‖ := by
  let f := ‖F x‖
  let a := ‖F x+J x hn‖
  let b := ‖F x+J x ht‖
  have h1 := hm (mem_univ ht)
  change a+β/2*‖hn‖^2 ≤ b+β/2*‖ht‖^2 at h1
  have h2 := htm (mem_univ hn)
  change b^2+β*f*‖ht‖^2 ≤ a^2+β*f*‖hn‖^2 at h2
  have hgap := normModel_gap F J β x hn hm
  change β/2*‖hn‖^2 ≤ f-(a+β/2*‖hn‖^2) at hgap
  refine ⟨?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    by_contra! hl
    have hs := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl
    have hab : b < a := by
      by_contra! hge
      have haa : 0 ≤ a := norm_nonneg _
      nlinarith [mul_pos (mul_pos hβ hf) (sub_pos.mpr hs), (sq_le_sq₀ haa (haa.trans hge)).mpr hge]
    have haf : a ≤ f := by nlinarith [mul_nonneg hβ.le (sq_nonneg ‖hn‖)]
    have hprod := mul_pos (sub_pos.mpr hab) (show 0 < 2*f-a-b by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*f by dsimp [f]; positivity)]
  · by_cases hz : ‖hn‖ = 0
    · rw [hz, mul_zero]; positivity
    have hd := (norm_nonneg hn).lt_of_ne (Ne.symm hz)
    have hc := real_inner_le_norm (F x) (F x+J x hn)
    rw [inner_add_right, real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left] at hc
    have hl := abs_le.mp (abs_real_inner_le_norm ((J x).adjoint (F x)) hn) |>.1
    change f^2+⟪(J x).adjoint (F x),hn⟫ ≤ f*a at hc
    apply (le_div_iff₀ hf).mpr
    apply (mul_le_mul_iff_left₀ hd).mp
    change β*‖hn‖*f*‖hn‖ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ f from hf.le)]

theorem measure_lower (F : E → Y) (J : E → E →L[ℝ] Y) (x ht : E) {β M : ℝ}
    (hβ : 0 < β) (hf : 0 < ‖F x‖) (hM : ‖J x‖ ≤ M)
    (hm : IsMinOn (squaredModel F J (β*‖F x‖) x) univ ht) :
    ‖(J x).adjoint (F x)‖/‖F x‖ ≤ (1+M^2/(β*‖F x‖))*(β*‖ht‖) := by
  let A := J x
  let damping := β*‖F x‖
  have hdamping : 0 < damping := mul_pos hβ hf
  have h := GaussNewtonDualRates.squaredModel_first_order F J damping x ht hm
  change A.adjoint (F x+A ht)+damping • ht = 0 at h
  rw [map_add, add_assoc] at h
  have he := add_eq_zero_iff_eq_neg.mp h
  have hc := ((A.adjoint).comp A).le_opNorm ht
  rw [ContinuousLinearMap.norm_adjoint_comp_self] at hc
  have hnd : ‖A‖^2 ≤ M^2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hM)).mpr hM
  have hb : ‖A.adjoint (F x)‖ ≤ (M^2+damping)*‖ht‖ := by
    rw [he, norm_neg]
    have hh := norm_add_le (A.adjoint (A ht)) (damping • ht)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdamping] at hh
    change ‖A.adjoint (A ht)‖ ≤ ‖A‖*‖A‖*‖ht‖ at hc
    linarith [mul_le_mul_of_nonneg_right hnd (norm_nonneg ht)]
  apply (div_le_iff₀ hf).mpr
  change ‖A.adjoint (F x)‖ ≤ (1+M^2/damping)*(β*‖ht‖)*‖F x‖
  apply hb.trans_eq
  dsimp [damping]; field_simp; ring

theorem dual_local_step (A : E →L[ℝ] Y) (r : Y) {σ lam : ℝ} (hσ : 0<σ) (hlam : 0<lam)
    (hlocal : lam ≤ σ^2) (hdual : ∀ u, σ*‖u‖ ≤ ‖A.adjoint u‖) :
    ‖step A hlam r‖ ≤ σ*‖r‖/(σ^2+lam) := by
  let w := solve A.adjoint hlam r
  change ‖-A.adjoint w‖ ≤ _
  rw [norm_neg]
  by_cases hz : w=0
  · simp [hz]; positivity
  have hw := norm_pos_iff.mpr hz
  have hd := hdual w
  have heq : A (A.adjoint w)+lam • w=r := dual_equation A hlam r
  have hi := congrArg (fun v : Y ↦ ⟪v,w⟫) heq
  rw [inner_add_left,real_inner_smul_left,← A.adjoint_inner_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hi
  have hdual2 : lam*‖w‖ ≤ σ*‖A.adjoint w‖ := by
    have h := mul_le_mul_of_nonneg_left hd hσ.le
    nlinarith [mul_le_mul_of_nonneg_right hlocal hw.le]
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hw).mp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hdual2),
    mul_le_mul_of_nonneg_left (hi.trans_le (real_inner_le_norm r w)) hσ.le]

theorem nd_local_majorant (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E) {μ L : ℝ}
    (hμ : 0<μ) (hL : 0<L) (hf : 0<‖F x‖) (hl : L*‖F x‖ ≤ μ)
    (hd : ∀ u, Real.sqrt μ*‖u‖ ≤ ‖(J x).adjoint u‖)
    (hm : IsMinOn (squaredModel F J (L*‖F x‖) x) univ h) :
    normModel F J L x h ≤ L*‖F x‖^2/(μ+L*‖F x‖) + L/2*(μ*‖F x‖^2/(μ+L*‖F x‖)^2) := by
  have hσ := Real.sqrt_pos.mpr hμ
  have hσ2 := Real.sq_sqrt hμ.le
  have hlin := GaussNewtonDualRates.squaredModel_dual_linearization F J hσ (mul_pos hL hf).le x h hd hm
  have hstep := dual_local_step (J x) (F x) hσ (mul_pos hL hf) (by simpa only [hσ2] using hl) hd
  rw [←(three_model_decrease F J x h hL hf hm).1,hσ2] at hstep
  rw [hσ2] at hlin
  have hsq := (sq_le_sq₀ (norm_nonneg h) ((norm_nonneg h).trans hstep)).mpr hstep
  rw [div_pow,mul_pow,hσ2] at hsq
  apply (add_le_add hlin (mul_le_mul_of_nonneg_left hsq (by positivity : 0≤L/2))).trans_eq
  ring

theorem scalar_first_minima :
    IsMinOn (fun h : ℝ ↦ |2+h|+3*h^2) univ (-(1/6)) ∧
    IsMinOn (fun h : ℝ ↦ 1+(2+h)^2/4+3*h^2) univ (-(2/13)) := by
  constructor <;> intro v _
  · change |2+ -(1/6)|+3*(-(1/6))^2 ≤ |2+v|+3*v^2
    norm_num
    nlinarith [le_abs_self (2+v),sq_nonneg (6*v+1)]
  · change 1+(2+ -(2/13))^2/4+3*(-(2/13))^2 ≤ 1+(2+v)^2/4+3*v^2
    nlinarith [sq_nonneg (13*v+2)]

end GaussNewton.Upper
