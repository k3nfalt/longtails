import LongTails.Proofs.InnerChebyshevSpectral
import LongTails.Proofs.InnerQuadraticProductSpanConditioned
import LongTails.Proofs.GaussNewtonWeakConvexity
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.InnerQuadraticModelEmbedding

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma quadratic_gap (r : Y) (A : E →L[ℝ] Y) (lam : ℝ) (s v : E)
    (hn : A.adjoint (r+A s)+lam • s = 0) :
    (‖r+A v‖^2/2+lam/2*‖v‖^2)-(‖r+A s‖^2/2+lam/2*‖s‖^2) =
      ‖A (v-s)‖^2/2+lam/2*‖v-s‖^2 := by
  have he := congrArg (fun u : E ↦ ⟪u,v-s⟫) hn
  rw [inner_add_left, real_inner_smul_left, inner_zero_left,
    ContinuousLinearMap.adjoint_inner_left] at he
  have hv : v = s+(v-s) := by abel
  have hr : r+A v = (r+A s)+A (v-s) := by simp only [map_sub]; abel
  have hn₁ := norm_add_sq_real (r+A s) (A (v-s))
  have hn₂ := norm_add_sq_real s (v-s)
  rw [← hr] at hn₁
  rw [← hv] at hn₂
  linear_combination hn₁/2+lam/2*hn₂+he

lemma quadratic_minimum (r : Y) (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 ≤ lam) (s : E)
    (hn : A.adjoint (r+A s)+lam • s = 0) :
    IsMinOn (fun v ↦ ‖r+A v‖^2/2+lam/2*‖v‖^2) univ s := by
  intro v _
  change (_ : ℝ) ≤ _
  have hg := quadratic_gap r A lam s v hn
  have hpos : 0 ≤ ‖A (v-s)‖^2/2+lam/2*‖v-s‖^2 := by positivity
  linarith

lemma quadratic_unique (r : Y) (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (s v : E)
    (hn : A.adjoint (r+A s)+lam • s = 0)
    (hv : IsMinOn (fun z ↦ ‖r+A z‖^2/2+lam/2*‖z‖^2) univ v) : v = s := by
  have hm := hv (mem_univ s)
  change (_ : ℝ) ≤ _ at hm
  have hg := quadratic_gap r A lam s v hn
  have hsq : ‖v-s‖^2 = 0 := by nlinarith [sq_nonneg ‖A (v-s)‖,sq_nonneg ‖v-s‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

lemma linearized_residual_nonzero (r : Y) (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam)
    (hr : r ≠ 0) (s : E) (hn : A.adjoint (r+A s)+lam • s = 0) : r+A s ≠ 0 := by
  intro hz
  rw [hz, map_zero, zero_add] at hn
  have hs := (smul_eq_zero.mp hn).resolve_left hlam.ne'
  exact hr (by simpa [hs] using hz)

lemma norm_model_gap (r : Y) (A : E →L[ℝ] Y) {lam : ℝ}
    (s v : E) (hd : r+A s ≠ 0) (hn : A.adjoint (r+A s)+lam • s = 0) :
    (lam/‖r+A s‖)/2*‖v-s‖^2 ≤
      (‖r+A v‖+(lam/‖r+A s‖)/2*‖v‖^2)-
        (‖r+A s‖+(lam/‖r+A s‖)/2*‖s‖^2) := by
  have hdpos := norm_pos_iff.mpr hd
  have he := congrArg (fun u : E ↦ ⟪u,v-s⟫) hn
  rw [inner_add_left, real_inner_smul_left, inner_zero_left,
    ContinuousLinearMap.adjoint_inner_left] at he
  have hv : v = s+(v-s) := by abel
  have hr : r+A v = (r+A s)+A (v-s) := by simp only [map_sub]; abel
  have hs := real_inner_le_norm (r+A s) (r+A v)
  rw [hr, inner_add_right, real_inner_self_eq_norm_sq] at hs
  rw [← hr] at hs
  have hnv := norm_add_sq_real s (v-s)
  rw [← hv] at hnv
  have hm := congrArg (fun z : ℝ ↦ lam*z) hnv
  apply (mul_le_mul_iff_left₀ (show 0 < 2*‖r+A s‖ by positivity)).mp
  field_simp
  nlinarith

lemma norm_model_minimum (r : Y) (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam)
    (s : E) (hd : r+A s ≠ 0) (hn : A.adjoint (r+A s)+lam • s = 0) :
    IsMinOn (fun v ↦ ‖r+A v‖+(lam/‖r+A s‖)/2*‖v‖^2) univ s := by
  intro v _
  change (_ : ℝ) ≤ _
  have hg := norm_model_gap r A s v hd hn
  have hp : 0 ≤ (lam/‖r+A s‖)/2*‖v-s‖^2 := by positivity
  linarith

lemma norm_model_unique (r : Y) (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam)
    (s v : E) (hd : r+A s ≠ 0) (hn : A.adjoint (r+A s)+lam • s = 0)
    (hv : IsMinOn (fun z ↦ ‖r+A z‖+(lam/‖r+A s‖)/2*‖z‖^2) univ v) : v = s := by
  have hm := hv (mem_univ s)
  change (_ : ℝ) ≤ _ at hm
  have hg := norm_model_gap r A s v hd hn
  have hβ : 0 < lam/‖r+A s‖ := div_pos hlam (norm_pos_iff.mpr hd)
  have hsq : ‖v-s‖^2 = 0 := by nlinarith [sq_nonneg ‖v-s‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

omit [CompleteSpace E] [CompleteSpace Y] in
lemma three_squares_identity (r : Y) (A : E →L[ℝ] Y) (lam τ : ℝ) (v : E) :
    ‖r+A v‖^2/(2*τ)+(lam/τ)/2*‖v‖^2 =
      (‖r+A v‖^2/2+lam/2*‖v‖^2)/τ := by ring

lemma three_squares_minimum (r : Y) (A : E →L[ℝ] Y) {lam τ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (s : E) (hn : A.adjoint (r+A s)+lam • s = 0) :
    IsMinOn (fun v ↦ ‖r+A v‖^2/(2*τ)+(lam/τ)/2*‖v‖^2) univ s := by
  intro v hv
  change (_ : ℝ) ≤ _
  dsimp only
  rw [three_squares_identity, three_squares_identity]
  exact div_le_div_of_nonneg_right (quadratic_minimum r A hlam s hn hv) hτ.le

end LongTails.Proofs.InnerQuadraticModelEmbedding

namespace LongTails.Proofs.InnerQuadraticModelEmbedding

open OracleTemplate
open LongTails.Setups.InnerQuadraticProductSpan (Vec Instance sqNorm rhs)
open LongTails.Setups.InnerQuadraticProductSpanConditioned
open InnerChebyshevSpectral

def forward {d : ℕ} (I : Instance d) : Euclidean d →L[ℝ] Euclidean (d+1) :=
  ((coordinates (d+1)).symm.toLinearMap.comp
    (I.forward.comp (coordinates d).toLinearMap)).toContinuousLinearMap

def residual {d : ℕ} (I : Instance d) : Euclidean (d+1) :=
  (coordinates (d+1)).symm I.residual

def solution {d : ℕ} (I : Instance d) : Euclidean d := (coordinates d).symm I.solution

lemma adjoint_eq {d : ℕ} (I : Instance d)
    (hadj : ∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i)
    (y : Euclidean (d+1)) :
    (forward I).adjoint y = (coordinates d).symm (I.adjoint (coordinates (d+1) y)) := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, inner_coordinates, inner_coordinates]
  have h := hadj (coordinates d x) (coordinates (d+1) y)
  simpa only [forward, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, mul_comm] using h

lemma normal_equation (p : Params) (I : Instance p.dimension)
    (O : Oracle (Vec p.dimension) (Vec p.dimension)) (hO : spec.admissible p I O) :
    (forward I).adjoint (residual I+forward I (solution I))+
      damping p.q • solution I = 0 := by
  rw [adjoint_eq I hO.1]
  apply (coordinates p.dimension).injective
  change I.adjoint (I.residual+I.forward I.solution)+damping p.q • I.solution = 0
  rw [map_add, hO.2.1]
  have hn := hO.2.2.1
  change I.adjoint (I.forward I.solution)+damping p.q • I.solution = rhs p.dimension at hn
  calc
    _ = (I.adjoint (I.forward I.solution)+damping p.q • I.solution)-rhs p.dimension := by abel
    _ = 0 := by rw [hn, sub_self]

lemma residual_ne_zero (p : Params) (hp : spec.valid p) (I : Instance p.dimension)
    (O : Oracle (Vec p.dimension) (Vec p.dimension)) (hO : spec.admissible p I O) :
    residual I ≠ 0 := by
  intro hr
  have hr' : I.residual = 0 := by
    have he := congrArg (coordinates (p.dimension+1)) hr
    simpa only [residual, LinearEquiv.apply_symm_apply, map_zero] using he
  have hg := hO.2.1
  rw [hr', map_zero] at hg
  have hi := congrFun hg (⟨0,hp.1⟩ : Fin p.dimension)
  norm_num [rhs] at hi

lemma linearized_residual_ne_zero (p : Params) (hp : spec.valid p) (I : Instance p.dimension)
    (O : Oracle (Vec p.dimension) (Vec p.dimension)) (hO : spec.admissible p I O) :
    residual I+forward I (solution I) ≠ 0 :=
  linearized_residual_nonzero (residual I) (forward I)
    (InnerQuadraticProductSpanConditioned.damping_pos hp.2.2.2)
    (residual_ne_zero p hp I O hO) (solution I) (normal_equation p I O hO)

lemma objective_identity (p : Params) (I : Instance p.dimension) (v : Vec p.dimension) :
    modelObjective p.q I v =
      ‖residual I+forward I ((coordinates p.dimension).symm v)‖^2/2+
        damping p.q/2*‖(coordinates p.dimension).symm v‖^2 := by
  have h₁ := norm_coordinates ((coordinates (p.dimension+1)).symm (I.residual+I.forward v))
  have h₂ := norm_coordinates ((coordinates p.dimension).symm v)
  simp only [LinearEquiv.apply_symm_apply] at h₁ h₂
  unfold modelObjective
  rw [h₁,h₂]
  congr 1
  · change (1/2:ℝ)*‖(coordinates (p.dimension+1)).symm (I.residual+I.forward v)‖^2 = _
    rw [map_add]
    simp only [residual, forward, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    ring

lemma finite_quadratic_minimum (p : Params) (hp : spec.valid p) (I : Instance p.dimension)
    (O : Oracle (Vec p.dimension) (Vec p.dimension)) (hO : spec.admissible p I O) :
    IsMinOn (modelObjective p.q I) univ I.solution := by
  intro v _
  change modelObjective p.q I I.solution ≤ modelObjective p.q I v
  rw [objective_identity p I I.solution, objective_identity p I v]
  exact quadratic_minimum (residual I) (forward I)
    (InnerQuadraticProductSpanConditioned.damping_pos hp.2.2.2).le (solution I)
    (normal_equation p I O hO) (mem_univ _)

lemma finite_norm_model (p : Params) (hp : spec.valid p) (I : Instance p.dimension)
    (O : Oracle (Vec p.dimension) (Vec p.dimension)) (hO : spec.admissible p I O) :
    0 < damping p.q/‖residual I+forward I (solution I)‖ ∧
    IsMinOn (fun v ↦ ‖residual I+forward I v‖+
      (damping p.q/‖residual I+forward I (solution I)‖)/2*‖v‖^2) univ (solution I) := by
  have hlam := InnerQuadraticProductSpanConditioned.damping_pos hp.2.2.2
  have hd := linearized_residual_ne_zero p hp I O hO
  exact ⟨div_pos hlam (norm_pos_iff.mpr hd),
    norm_model_minimum (residual I) (forward I) hlam (solution I) hd (normal_equation p I O hO)⟩

lemma finite_three_squares_model (p : Params) (hp : spec.valid p) (I : Instance p.dimension)
    (O : Oracle (Vec p.dimension) (Vec p.dimension)) (hO : spec.admissible p I O) :
    0 < ‖residual I‖ ∧ 0 < damping p.q/‖residual I‖ ∧
    IsMinOn (fun v ↦ ‖residual I+forward I v‖^2/(2*‖residual I‖)+
      (damping p.q/‖residual I‖)/2*‖v‖^2) univ (solution I) := by
  have hlam := InnerQuadraticProductSpanConditioned.damping_pos hp.2.2.2
  have hr := norm_pos_iff.mpr (residual_ne_zero p hp I O hO)
  exact ⟨hr, div_pos hlam hr, three_squares_minimum (residual I) (forward I) hlam.le hr
    (solution I) (normal_equation p I O hO)⟩

lemma affine_hasFDerivAt (p : Params) (I : Instance p.dimension) (x : Euclidean p.dimension) :
    HasFDerivAt (fun v ↦ residual I+forward I v) (forward I) x :=
  (forward I).hasFDerivAt.const_add (residual I)

lemma affine_jacobian_lipschitz (p : Params) (I : Instance p.dimension) {L : ℝ} (hL : 0 ≤ L)
    (x y : Euclidean p.dimension) : ‖forward I-forward I‖ ≤ L*‖x-y‖ := by
  simp only [sub_self, norm_zero]
  positivity

end LongTails.Proofs.InnerQuadraticModelEmbedding

namespace LongTails.Proofs.InnerQuadraticModelEmbedding

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma three_squares_unique (r : Y) (A : E →L[ℝ] Y) {lam τ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (s v : E)
    (hn : A.adjoint (r+A s)+lam • s = 0)
    (hv : IsMinOn (fun z ↦ ‖r+A z‖^2/(2*τ)+(lam/τ)/2*‖z‖^2) univ v) : v = s := by
  apply quadratic_unique r A hlam s v hn
  intro z _
  have hz := hv (mem_univ z)
  change ‖r+A v‖^2/(2*τ)+(lam/τ)/2*‖v‖^2 ≤
    ‖r+A z‖^2/(2*τ)+(lam/τ)/2*‖z‖^2 at hz
  rw [three_squares_identity, three_squares_identity] at hz
  exact (div_le_div_iff_of_pos_right hτ).mp hz

end LongTails.Proofs.InnerQuadraticModelEmbedding

namespace LongTails.Proofs.InnerQuadraticModelEmbedding

open OracleTemplate
open LongTails.Setups.InnerQuadraticProductSpan (Vec Instance sqNorm)
open LongTails.Setups.InnerQuadraticProductSpanConditioned
open InnerChebyshevSpectral

lemma step_error_identity {d : ℕ} (I : Instance d) (v : Vec d) :
    sqNorm (v-I.solution) = ‖(coordinates d).symm v-solution I‖^2 := by
  have hn := norm_coordinates ((coordinates d).symm (v-I.solution))
  simpa only [LinearEquiv.apply_symm_apply, map_sub, solution] using hn

lemma step_accuracy_iff {d : ℕ} (I : Instance d) (v : Vec d) (η : ℝ) :
    sqNorm (v-I.solution) ≤ η^2*sqNorm I.solution ↔
      ‖(coordinates d).symm v-solution I‖^2 ≤ η^2*‖solution I‖^2 := by
  rw [step_error_identity]
  have hs : sqNorm I.solution = ‖solution I‖^2 := by
    simpa only [LinearEquiv.apply_symm_apply, solution] using
      norm_coordinates ((coordinates d).symm I.solution)
  rw [hs]

lemma hard_norm_model_minimum (p : Params) (hp : spec.valid p) :
    let I := InnerQuadraticProductSpanConditioned.hardInstanceQ p.dimension p.q
    0 < damping p.q/‖residual I+forward I (solution I)‖ ∧
    IsMinOn (fun v ↦ ‖residual I+forward I v‖+
      (damping p.q/‖residual I+forward I (solution I)‖)/2*‖v‖^2) univ (solution I) :=
  finite_norm_model p hp _ _ (InnerQuadraticProductSpanConditioned.hard_admissibleQ p hp)

lemma hard_three_squares_minimum (p : Params) (hp : spec.valid p) :
    let I := InnerQuadraticProductSpanConditioned.hardInstanceQ p.dimension p.q
    0 < ‖residual I‖ ∧ 0 < damping p.q/‖residual I‖ ∧
    IsMinOn (fun v ↦ ‖residual I+forward I v‖^2/(2*‖residual I‖)+
      (damping p.q/‖residual I‖)/2*‖v‖^2) univ (solution I) :=
  finite_three_squares_model p hp _ _
    (InnerQuadraticProductSpanConditioned.hard_admissibleQ p hp)

end LongTails.Proofs.InnerQuadraticModelEmbedding
