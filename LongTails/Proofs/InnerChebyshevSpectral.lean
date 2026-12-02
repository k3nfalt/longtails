import LongTails.Setups.InnerQuadraticProductSpanConditioned
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.InnerChebyshevSpectral

open LongTails.Setups.InnerQuadraticProductSpan (Vec Instance sqNorm rhs)
open LongTails.Setups.InnerQuadraticProductSpanConditioned

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev coordinates (d : ℕ) : Euclidean d ≃ₗ[ℝ] Vec d := WithLp.linearEquiv 2 ℝ (Vec d)

def normalLinear {d : ℕ} (q : ℝ) (I : Instance d) : Vec d →ₗ[ℝ] Vec d :=
  I.adjoint.comp I.forward+damping q • LinearMap.id

def euclideanNormal {d : ℕ} (q : ℝ) (I : Instance d) : Euclidean d →ₗ[ℝ] Euclidean d :=
  (coordinates d).symm.toLinearMap.comp ((normalLinear q I).comp (coordinates d).toLinearMap)

lemma normalLinear_apply {d : ℕ} (q : ℝ) (I : Instance d) (v : Vec d) :
    normalLinear q I v = normalProduct q I v := rfl

lemma inner_coordinates {d : ℕ} (x y : Euclidean d) :
    ⟪x,y⟫ = ∑ i, (coordinates d x) i*(coordinates d y) i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  funext i
  change y i*x i = x i*y i
  ring

lemma norm_coordinates {d : ℕ} (x : Euclidean d) : sqNorm (coordinates d x) = ‖x‖^2 :=
  (EuclideanSpace.real_norm_sq_eq x).symm

lemma normal_inner {d : ℕ} (q : ℝ) (I : Instance d)
    (hadj : ∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i)
    (x y : Euclidean d) :
    ⟪x,euclideanNormal q I y⟫ =
      (∑ j, I.forward (coordinates d x) j*I.forward (coordinates d y) j)+
        damping q*⟪x,y⟫ := by
  rw [inner_coordinates, inner_coordinates, hadj]
  simp only [euclideanNormal, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, normalLinear, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma normal_symmetric {d : ℕ} (q : ℝ) (I : Instance d)
    (hadj : ∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i) :
    (euclideanNormal q I).IsSymmetric := by
  intro x y
  have hc : ⟪euclideanNormal q I x,y⟫ = ⟪y,euclideanNormal q I x⟫ := real_inner_comm _ _
  rw [hc, normal_inner q I hadj, normal_inner q I hadj]
  rw [real_inner_comm x y]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma normal_energy_bounds {d : ℕ} (q : ℝ) (I : Instance d)
    (hadj : ∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i)
    (hupper : ∀ v, sqNorm (I.forward v) ≤ 4*sqNorm v) (x : Euclidean d) :
    damping q*‖x‖^2 ≤ ⟪x,euclideanNormal q I x⟫ ∧
      ⟪x,euclideanNormal q I x⟫ ≤ (4+damping q)*‖x‖^2 := by
  rw [normal_inner q I hadj, real_inner_self_eq_norm_sq]
  have hnorm : (∑ j, I.forward (coordinates d x) j*I.forward (coordinates d x) j) =
      sqNorm (I.forward (coordinates d x)) := by simp only [sqNorm, pow_two]
  rw [hnorm]
  have hu := hupper (coordinates d x)
  rw [norm_coordinates] at hu
  have hn : 0 ≤ sqNorm (I.forward (coordinates d x)) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor <;> nlinarith

lemma eigenvalue_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (H : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    (values : ι → ℝ) {m M : ℝ} (heigen : ∀ i, H (b i) = values i • b i)
    (hbound : ∀ x, m*‖x‖^2 ≤ ⟪x,H x⟫ ∧ ⟪x,H x⟫ ≤ M*‖x‖^2) (i : ι) :
    m ≤ values i ∧ values i ≤ M := by
  have hb := hbound (b i)
  rw [heigen, real_inner_smul_right, real_inner_self_eq_norm_sq] at hb
  simpa using hb

end LongTails.Proofs.InnerChebyshevSpectral
