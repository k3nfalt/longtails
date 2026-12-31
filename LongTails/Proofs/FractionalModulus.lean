import LongTails.Algorithms.FractionalKernel
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

noncomputable section

open Finset Matrix Set Filter LongTails.Algorithms.Fractional
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

namespace LongTails.Proofs.Fractional

variable {n : ℕ}

private def base (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ) + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.of (fun _ _ => 1)

private lemma base_psd (n : ℕ) : (base n).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [base, Matrix.one_apply, eq_comm]
  intro x
  have hc := sum_mul_sq_le_sq_mul_sq univ x (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  rw [base, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    star_trivial, smul_eq_mul]
  simp only [dotProduct, mulVec, of_apply, one_mul, ← Finset.sum_mul, ← pow_two]
  nlinarith [sum_nonneg (s := univ) (fun i _ => sq_nonneg (x i))]

private lemma base_strict (i j : Fin n) (h : i ≠ j) : (base n * base n) i j < 0 := by
  unfold base
  rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one]
  simp [h, Matrix.mul_apply]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma strict_of_weak (D : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j, i ≠ j → (D * D) i j < 0)
    (hw : ∀ i j, i ≠ j → D i j ≤ 0) (i j : Fin n) (h : i ≠ j) : D i j < 0 := by
  refine lt_of_le_of_ne (hw i j h) ?_
  intro he
  apply (hs i j h).not_ge
  rw [Matrix.mul_apply]
  apply sum_nonneg
  intro k _
  by_cases hi : i = k
  · subst k; simp [he]
  by_cases hj : k = j
  · subst k; simp [he]
  exact mul_nonneg_of_nonpos_of_nonpos (hw i k hi) (hw k j hj)

lemma sqrt_negative {M : Matrix (Fin n) (Fin n) ℝ} (hm : M.PosSemidef)
    (hn : ∀ i j, i ≠ j → M i j < 0) (i j : Fin n) (h : i ≠ j) :
    CFC.sqrt M i j < 0 := by
  let B := base n * base n
  let X := fun t : ℝ => (1 - t) • B + t • M
  let D := fun t => CFC.sqrt (X t)
  let P := fun t => ∀ i j, i ≠ j → D t i j ≤ 0
  have hb : B.PosSemidef := by simpa only [sq] using (base_psd n).pow 2
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ X t :=
    ((hb.smul (sub_nonneg.mpr ht.2)).add (hm.smul ht.1)).nonneg
  have hc : ContinuousOn D (Icc (0 : ℝ) 1) :=
    CFC.continuousOn_sqrt.comp (show ContinuousOn X (Icc (0 : ℝ) 1) by unfold X; fun_prop) hx
  have hc' (i j : Fin n) : ContinuousOn (fun t => D t i j) (Icc (0 : ℝ) 1) := by
    fun_prop
  have hs (t) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : P t) :
      ∀ i j, i ≠ j → D t i j < 0 := by
    refine strict_of_weak (D t) ?_ ht'
    intro a b hab
    rw [← sq, show D t ^ 2 = X t from CFC.sq_sqrt _ (hx t ht)]
    simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa [B] using base_strict a b hab
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (base_strict a b hab).le)
      (mul_neg_of_pos_of_neg ht0 (hn a b hab))
  have hl (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, P t ↔ P u := by
    by_cases hpt : P t
    · simp only [hpt, true_iff]
      unfold P
      simp only [eventually_all]
      intro a b hab
      exact ((hc' a b t ht).eventually (gt_mem_nhds (hs t ht hpt a b hab))).mono
        fun _ hh => le_of_lt hh
    · simp only [hpt, false_iff]
      unfold P at hpt
      push Not at hpt
      obtain ⟨a,b,hab,he⟩ := hpt
      exact ((hc' a b t ht).eventually (lt_mem_nhds he)).mono fun u hu hpu =>
        (not_le_of_gt hu) (hpu a b hab)
  have he : P 0 ↔ P 1 := isPreconnected_Icc.induction₂ (fun t u => P t ↔ P u)
    hl (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hz : P 0 := by
    intro a b hab
    have h0 : D 0 = base n := by
      simp only [D, X, sub_zero, one_smul, zero_smul, add_zero]
      exact (CFC.sqrt_eq_iff _ _ hb.nonneg (base_psd n).nonneg).mpr rfl
    rw [h0]
    simp [base, hab]
  simpa [D, X] using hs 1 (right_mem_Icc.mpr zero_le_one) (he.mp hz) i j h

variable {A : Matrix (Fin n) (Fin n) ℝ}

lemma gram_psd (A : Matrix (Fin n) (Fin n) ℝ) : (Aᵀ * A).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self A

lemma modulus_square (A : Matrix (Fin n) (Fin n) ℝ) :
    modulus A * modulus A = Aᵀ * A := by
  rw [← sq]
  exact CFC.sq_sqrt _ (gram_psd A).nonneg

lemma modulus_psd (A : Matrix (Fin n) (Fin n) ℝ) :
    (modulus A).PosSemidef := (CFC.sqrt_nonneg _).posSemidef

lemma modulus_symm (A : Matrix (Fin n) (Fin n) ℝ) : (modulus A)ᵀ = modulus A := by
  simpa using (modulus_psd A).isHermitian.eq

lemma modulus_unit (ha : IsUnit A) : IsUnit (modulus A) := by
  have hh : IsUnit (modulus A * modulus A) := by
    rw [modulus_square]
    exact (by rwa [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det] : IsUnit Aᵀ).mul ha
  exact isUnit_of_mul_isUnit_left hh

lemma weight_eq (ha : IsUnit A) : modulus A *ᵥ weight A = 1 := by
  unfold weight
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (modulus_unit ha)), one_mulVec]

lemma weight_pos (ha : IsUnit A) (hn : ∀ i j, i ≠ j → (Aᵀ * A) i j < 0)
    (i : Fin n) : 0 < weight A i := by
  have hD (i j : Fin n) (h : i ≠ j) : modulus A i j < 0 :=
    sqrt_negative (gram_psd _) hn i j h
  let v : Fin n → ℝ := fun i => min 0 (weight A i)
  have he (k : Fin n) (hk : weight A k ≤ 0) : 1 ≤ (modulus A *ᵥ v) k := by
    conv_lhs => change (1 : Fin n → ℝ) k; rw [← weight_eq ha]
    simp only [mulVec, dotProduct]
    apply sum_le_sum
    intro j _
    by_cases h : k = j
    · subst j; simp [v, min_eq_right hk]
    exact mul_le_mul_of_nonpos_left (min_le_right _ _) (hD k j h).le
  have hv : v = 0 := by
    by_contra h
    have hh := ((modulus_psd A).posDef_iff_isUnit.mpr
      (modulus_unit ha)).dotProduct_mulVec_pos h
    rw [star_trivial] at hh
    apply hh.not_ge
    apply sum_nonpos
    intro k _
    rcases le_total (weight A k) 0 with hk | hk
    · exact mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (by linarith [he k hk])
    simp [v, min_eq_left hk]
  by_contra! h
  have := he i h
  simp [hv] at this
  linarith

end LongTails.Proofs.Fractional
