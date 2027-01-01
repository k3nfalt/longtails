import LongTails.Proofs.FractionalMixing
import LongTails.Proofs.FractionalWeights

noncomputable section

open Finset Matrix LongTails.Algorithms.Fractional
open scoped Real RealInnerProductSpace

namespace LongTails.Proofs.Fractional

variable {n d : ℕ} {p : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma edge_sum {F : E → E} (hm : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫)
    (y : Fin n → E) (B : Matrix (Fin n) (Fin n) ℝ)
    (hs : Bᵀ = B) (hb : ∀ i j, i ≠ j → B i j ≤ 0) :
    0 ≤ ∑ i, ∑ j, B i j * ⟪F (y i), y j - y i⟫ := by
  let f (i j : Fin n) := B i j * ⟪F (y i), y j - y i⟫
  have he (i j : Fin n) : 0 ≤ f i j + f j i := by
    by_cases h : i = j
    · simp [f, h]
    have hji : B j i = B i j := congrArg (fun M => M i j) hs
    have hu := mul_nonpos_of_nonpos_of_nonneg (hb i j h) (hm (y i) (y j))
    simp only [f, hji, inner_sub_left, inner_sub_right] at hu ⊢
    linarith
  have h : 0 ≤ ∑ i, ∑ j, (f i j + f j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => he i j
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => f j i)] at h
  exact nonneg_of_mul_nonneg_right (by rw [two_mul]; exact h) (by norm_num : (0 : ℝ) < 2)

lemma grounded {F : E → E} (hm : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫)
    {z : E} (hz : F z = 0) (y : Fin n → E) (D : Matrix (Fin n) (Fin n) ℝ)
    (hs : Dᵀ = D) (hd : ∀ i j, i ≠ j → D i j ≤ 0) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (he : D *ᵥ w = 1) :
    0 ≤ ∑ i, ⟪w i • F (y i), mix D (fun j => w j • y j) i - z⟫ := by
  let B := Matrix.of fun i j => w i * D i j * w j
  have hb : Bᵀ = B := by
    ext i j
    have hij : D j i = D i j := congrArg (fun M => M i j) hs
    simp only [B, transpose_apply, of_apply, hij]
    ring
  have h1 := edge_sum hm y B hb fun i j h =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (hw i).le (hd i j h)) (hw j).le
  have h2 : 0 ≤ ∑ i, w i * ⟪F (y i), y i - z⟫ := by
    refine sum_nonneg fun i _ => mul_nonneg (hw i).le ?_
    simpa [hz] using hm (y i) z
  refine (add_nonneg h1 h2).trans_eq ?_
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hr : ∑ j, D i j * w j = 1 := congrFun he i
  simp only [B, of_apply, mix, inner_sub_right, inner_sum, real_inner_smul_left,
    real_inner_smul_right, mul_sub, sum_sub_distrib]
  have hrow (c : ℝ) : ∑ j, w i * D i j * w j * c = w i * c := by
    simp_rw [mul_assoc (w i) (D i _) (w _), ← Finset.sum_mul, ← Finset.mul_sum, hr, mul_one]
  rw [hrow]
  have hmain : ∑ j, w i * D i j * w j * ⟪F (y i), y j⟫ =
      ∑ j, D i j * (w j * (w i * ⟪F (y i), y j⟫)) := by
    exact sum_congr rfl fun j _ => by ring
  linarith only [hmain]

lemma trajectory_bound {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) {z} (hz : F z = 0)
    (hp : 0 < p) (hp' : p < 1) {α b η : ℝ} (hα : 0 ≤ α) (hb : 0 < b) (hη : 0 < η)
    (hc : α + b ≤ Real.cos (p * (π / 2))) (hab : α + b / 2 ≤ 1)
    (y h : Fin n → EuclideanSpace ℝ (Fin d))
    (herr : ∀ i, ‖h i - F (y i)‖ ≤ (α + b / 2) * ‖h i‖)
    (hrun : mix (triangle p n) (fun i => weight (triangle p n) i • y i) =
      fun i => (-η) • (weight (triangle p n) i • h i)) :
    let H := fun i => weight (triangle p n) i • h i
    η * (b / 2) * (∑ i, ‖H i‖ ^ 2) ≤ 2 * ‖z‖ * ∑ i, ‖H i‖ := by
  let A := triangle p n
  let w := weight A
  let G := fun i => w i • F (y i)
  let H := fun i => w i • h i
  have ha := tri_unit p n
  have hw : ∀ i, 0 < w i := weight_pos ha (gram_neg hp hp')
  have hg (i) : ‖H i - G i‖ ≤ (α + b / 2) * ‖H i‖ := by
    unfold H G
    rw [← smul_sub, norm_smul, norm_smul, mul_left_comm (α + b / 2)]
    exact mul_le_mul_of_nonneg_left (herr i) (norm_nonneg _)
  have he := phase_pairing hp hp' (show 0 ≤ α + b / 2 by positivity) H G hg
  have hlow : b / 2 * (∑ i, ‖H i‖ ^ 2) ≤ ∑ i, ⟪G i, mix (phase A) H i⟫ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)) he
  have hground := grounded hm hz y (modulus A) (modulus_symm A)
    (fun i j hne => (sqrt_negative (gram_psd A) (gram_neg hp hp') i j hne).le)
    w hw (weight_eq ha)
  have hmix : mix (modulus A) (fun i => w i • y i) =
      fun i => (-η) • mix (phase A) H i := by
    rw [← phase_mul (A := A) ha, mix_mul]
    change mix (phase A) (mix (triangle p n) (fun i => weight (triangle p n) i • y i)) = _
    rw [hrun, mix_smul]
  rw [hmix] at hground
  change 0 ≤ ∑ i, ⟪G i, (-η) • mix (phase A) H i - z⟫ at hground
  simp only [inner_sub_right, real_inner_smul_right, sum_sub_distrib, ← Finset.mul_sum] at hground
  have hroot : -(∑ i, ⟪G i, z⟫) ≤ 2 * ‖z‖ * ∑ i, ‖H i‖ := by
    rw [← sum_neg_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have hnorm : ‖G i‖ ≤ 2 * ‖H i‖ := by
      have hh := norm_sub_norm_le (G i) (H i)
      rw [norm_sub_rev] at hh
      linarith [hg i, mul_le_mul_of_nonneg_right hab (norm_nonneg (H i))]
    have hs := (neg_le_abs _).trans (abs_real_inner_le_norm (G i) z)
    linarith only [hs, mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)]
  change η * (b / 2) * (∑ i, ‖H i‖ ^ 2) ≤ 2 * ‖z‖ * ∑ i, ‖H i‖
  linarith only [mul_le_mul_of_nonneg_left hlow hη.le, hground, hroot]

end LongTails.Proofs.Fractional
