import LongTails.Proofs.FractionalModulus
import LongTails.Proofs.FractionalSymbol
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Spectrum

noncomputable section

open Matrix LongTails.Algorithms.Fractional
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace LongTails.Proofs.Fractional

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def phase (A : Matrix (Fin n) (Fin n) ℝ) := modulus A * A⁻¹

lemma phase_mul (ha : IsUnit A) : phase A * A = modulus A := by
  rw [phase, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp ha), mul_one]

lemma phase_orthogonal (ha : IsUnit A) : (phase A)ᵀ * phase A = 1 := by
  have hh := A.isUnit_iff_isUnit_det.mp ha
  unfold phase
  rw [transpose_mul, modulus_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (modulus A),
    modulus_square, Matrix.mul_assoc Aᵀ, Matrix.mul_nonsing_inv _ hh, mul_one,
    ← transpose_mul, Matrix.mul_nonsing_inv _ hh, transpose_one]

abbrev liftC : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix

lemma lift_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    liftC Aᵀ = (liftC A)ᴴ := by
  ext i j
  change (A j i : ℂ) = conj (A j i : ℂ)
  simp

lemma lift_modulus_pos (ha : IsUnit A) : (liftC (modulus A)).PosDef := by
  have hd := modulus_psd A
  have hh : (liftC (modulus A)).PosSemidef := by
    let B := CFC.sqrt (modulus A)
    have hB : Bᵀ = B := by simpa using (CFC.sqrt_nonneg (modulus A)).posSemidef.isHermitian.eq
    have hb : B * B = modulus A := by rw [← sq]; exact CFC.sq_sqrt _ hd.nonneg
    have h := Matrix.posSemidef_conjTranspose_mul_self (liftC B)
    rwa [← lift_transpose, hB, ← map_mul, hb] at h
  exact hh.posDef_iff_isUnit.mpr ((modulus_unit ha).map liftC)

lemma form_dot (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) :
    form A x = star x ⬝ᵥ (liftC A *ᵥ x) := by
  simp only [form, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change conj (x i) * x j * (A i j : ℂ) = conj (x i) * ((A i j : ℂ) * x j)
  ring

lemma lift_unitary (ha : IsUnit A) : liftC (phase A) ∈ unitary _ := by
  have h : star (liftC (phase A)) * liftC (phase A) = 1 := by
    rw [Matrix.star_eq_conjTranspose, ← lift_transpose, ← map_mul, phase_orthogonal ha, map_one]
  exact ⟨h, mul_eq_one_comm.mp h⟩

lemma phase_spectrum (ha : IsUnit A) {c : ℝ} (hs : ∀ x, c * ‖form A x‖ ≤ (form A x).re)
    (z : ℂ) (hz : z ∈ spectrum ℂ (liftC (phase A))) : c ≤ z.re := by
  have hn := spectrum.norm_eq_one_of_unitary (lift_unitary ha) hz
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have he : liftC (phase A) *ᵥ x = z • x := hx.apply_eq_smul
  let r := star x ⬝ᵥ (liftC (modulus A) *ᵥ x)
  have hr : 0 < r := (lift_modulus_pos ha).dotProduct_mulVec_pos hx.2
  have hf : form A x = conj z * r := by
    have heq : A = (phase A)ᵀ * modulus A := by
      rw [← phase_mul ha, ← Matrix.mul_assoc, phase_orthogonal ha, one_mul]
    rw [form_dot, heq, map_mul, lift_transpose, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_mulVec, he, star_smul, smul_dotProduct]
    rfl
  have hr' : r = ↑r.re := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp hr.le).2.symm
  have hpos : 0 < r.re := (lift_modulus_pos ha).re_dotProduct_pos hx.2
  have h := hs x
  rw [hf, hr', norm_mul, Complex.norm_conj, hn, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re] at h
  exact le_of_mul_le_mul_right h hpos

lemma phase_psd (ha : IsUnit A) {c : ℝ} (hs : ∀ x, c * ‖form A x‖ ≤ (form A x).re) :
    0 ≤ liftC (phase A) + star (liftC (phase A)) -
      algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ↑(2*c) := by
  let Q := liftC (phase A)
  have hq : IsStarNormal Q := isStarNormal_of_mem_unitary (lift_unitary ha)
  have h : 0 ≤ cfc (fun x : ℂ => id x + star (id x) - ↑(2*c)) Q := by
    apply cfc_nonneg
    intro z hz
    have ht := phase_spectrum ha hs z hz
    rw [Complex.nonneg_iff]
    simp
    linarith
  rwa [cfc_sub (fun x : ℂ => id x + star (id x)) (fun _ => ↑(2*c)) Q,
    cfc_add Q id (fun x : ℂ => star (id x)), cfc_star id Q, cfc_id ℂ Q hq,
    cfc_const (↑(2*c) : ℂ) Q hq] at h

lemma phase_lower (ha : IsUnit A) {c : ℝ} (hs : ∀ x, c * ‖form A x‖ ≤ (form A x).re)
    (x : Fin n → ℝ) : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (phase A *ᵥ x) := by
  let v : Fin n → ℂ := fun i => x i
  have he (B : Matrix (Fin n) (Fin n) ℝ) :
      star v ⬝ᵥ (liftC B *ᵥ v) = ↑(x ⬝ᵥ (B *ᵥ x)) := by
    change star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v) = _
    simp [dotProduct, mulVec, v, Complex.ofReal_sum]
  have hv : star v ⬝ᵥ v = ↑(x ⬝ᵥ x) := by simp [v, dotProduct, Complex.ofReal_sum]
  have h := (phase_psd ha hs).posSemidef.dotProduct_mulVec_nonneg v
  rw [Matrix.star_eq_conjTranspose, ← lift_transpose, Algebra.algebraMap_eq_smul_one,
    sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hv, he, he, dotProduct_transpose_mulVec] at h
  have h' := (Complex.nonneg_iff.mp h).1
  simp at h'
  linarith

end LongTails.Proofs.Fractional
