import LongTails.Proofs.GaussNewton.Secular
import LongTails.Proofs.GaussNewtonWoodbury
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped RealInnerProductSpace
open WithLp
open LongTails.Proofs.GaussNewtonWoodbury
namespace GaussNewtonJMLR.Spectral
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {ι : Type*} [Fintype ι]

structure Diagonalization (J : E →L[ℝ] Y) (ι : Type*) [Fintype ι] where
  basis : OrthonormalBasis ι ℝ Y
  value : ι → ℝ
  nonneg : ∀ i, 0 ≤ value i
  gram : ∀ y i, basis.repr (J (J.adjoint y)) i = value i * basis.repr y i

def decompose [FiniteDimensional ℝ Y] (J : E →L[ℝ] Y) :
    Diagonalization J (Fin (Module.finrank ℝ Y)) := by
  let T := J.toLinearMap.comp J.adjoint.toLinearMap
  have sym : T.IsSymmetric := by
    intro x y
    change ⟪J (J.adjoint x), y⟫ = ⟪x, J (J.adjoint y)⟫
    rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  let b := sym.eigenvectorBasis rfl
  let d := sym.eigenvalues rfl
  refine ⟨b, d, ?_, sym.eigenvectorBasis_apply_self_apply rfl⟩
  intro i
  have he : J (J.adjoint (b i)) = d i • b i := sym.apply_eigenvectorBasis rfl i
  have hn := congrArg (fun y ↦ ⟪y, b i⟫) he
  rw [← J.adjoint_inner_right, real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one] at hn
  exact hn ▸ sq_nonneg _

namespace Diagonalization
variable {J : E →L[ℝ] Y} (D : Diagonalization J ι)

def dual (r : Y) (t : ℝ) : Y :=
  D.basis.repr.symm (toLp 2 fun i ↦ D.basis.repr r i / (D.value i + t))

@[simp] theorem dual_coord (r : Y) (t : ℝ) (i : ι) :
    D.basis.repr (D.dual r t) i = D.basis.repr r i / (D.value i + t) := by simp [dual]

theorem dual_norm (r : Y) (t : ℝ) :
    ‖D.dual r t‖ ^ 2 = Secular.moment (D.basis.repr r) D.value 2 t := by
  rw [← D.basis.repr.norm_map (D.dual r t), EuclideanSpace.real_norm_sq_eq]
  simp [Secular.moment, dual_coord, div_pow]

theorem residual (r : Y) (t : ℝ) (h : ∀ i, D.value i + t = 0 → D.basis.repr r i = 0) :
    r + J (-J.adjoint (D.dual r t)) = t • D.dual r t := by
  apply D.basis.repr.injective
  ext i
  simp only [map_neg, map_add, PiLp.add_apply, PiLp.neg_apply, D.gram, map_smul,
    PiLp.smul_apply, smul_eq_mul, dual_coord]
  by_cases hz : D.value i + t = 0
  · simp [hz, h i hz]
  · field_simp [hz]; ring

theorem step_eq (r : Y) {t : ℝ} (ht : 0 < t) :
    step J ht r = -J.adjoint (D.dual r t) := by
  apply normal_injective J ht
  have he := step_normal J ht r
  have he' := congrArg J.adjoint
    (D.residual r t (fun i h ↦ False.elim ((add_pos_of_nonneg_of_pos (D.nonneg i) ht).ne' h)))
  simp only [map_add, map_smul] at he he'
  simp only [normal_apply, map_neg]
  simp only [map_neg] at he'
  calc
    _ = -J.adjoint r := by rw [eq_neg_iff_add_eq_zero]; abel_nf at he ⊢; exact he
    _ = _ := by abel_nf at he' ⊢; linear_combination (norm := abel) -he'

theorem residual_norm_sq (r : Y) {t : ℝ} (ht : 0 < t) :
    ‖r + J (step J ht r)‖ ^ 2 = t ^ 2 * Secular.moment (D.basis.repr r) D.value 2 t := by
  rw [D.step_eq r ht, D.residual r t (fun i h ↦
    False.elim ((add_pos_of_nonneg_of_pos (D.nonneg i) ht).ne' h)), norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, mul_pow, D.dual_norm]

end Diagonalization

variable {J : E →L[ℝ] Y}

theorem positive_minimizer (r : Y) (hr : r ≠ 0) {β t : ℝ} (ht : 0 < t)
    (root : t = β * ‖r + J (step J ht r)‖) :
    IsMinOn (fun h ↦ ‖r + J h‖ + β / 2 * ‖h‖ ^ 2) Set.univ (step J ht r) ∧
    ∀ v, IsMinOn (fun h ↦ ‖r + J h‖ + β / 2 * ‖h‖ ^ 2) Set.univ v → v = step J ht r := by
  have hn := LongTails.Proofs.InnerQuadraticModelEmbedding.linearized_residual_nonzero r J ht hr _
    (step_normal J ht r)
  have hb : t / ‖r + J (step J ht r)‖ = β :=
    (div_eq_iff (norm_ne_zero_iff.mpr hn)).mpr root
  exact ⟨hb ▸ step_norm_model J ht r hr, hb ▸ step_norm_unique J ht r hr⟩

theorem undamped_gap (r u : Y) {β : ℝ} (hβ : 0 ≤ β) (hfit : r = J (J.adjoint u))
    (hcert : β * ‖u‖ ≤ 1) (v : E) :
    β / 2 * ‖v - (-J.adjoint u)‖ ^ 2 ≤
    (‖r + J v‖ + β / 2 * ‖v‖ ^ 2) - (‖r + J (-J.adjoint u)‖ + β / 2 * ‖-J.adjoint u‖ ^ 2) := by
  let z := v - (-J.adjoint u)
  have hz : v = -J.adjoint u + z := by dsimp [z]; abel
  have hz' : r + J v = J z := by simp [z, hfit, add_comm]
  have hn := norm_add_sq_real (-J.adjoint u) z
  rw [← hz, norm_neg, inner_neg_left, J.adjoint_inner_left] at hn
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm u (J z)) hβ
  have hbound := mul_le_mul_of_nonneg_right hcert (norm_nonneg (J z))
  rw [hz', map_neg, ← hfit, add_neg_cancel, norm_zero, norm_neg]
  change β/2 * ‖z‖^2 ≤ _
  nlinarith [congrArg (fun a : ℝ ↦ β*a) hn]

end
end GaussNewtonJMLR.Spectral
