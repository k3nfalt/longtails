import LongTails.Proofs.MarkovOmissionRotation

open scoped RealInnerProductSpace
open Finset

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction

variable {d K M D s : ℕ}

structure Layout (d K M D : ℕ) where
  anchor : Fin K ↪ Fin d
  cell : (Fin K × Fin M × Fin D) ↪ Fin d
  sep : ∀ i j, anchor i ≠ cell j

abbrev Word (K M D : ℕ) := Fin K × Fin M → Fin D

noncomputable def axis (i : Fin d) : Space d := EuclideanSpace.single i 1

lemma axis_dot (i : Fin d) (x : Space d) : ⟪axis i,x⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_left]

lemma axis_pair (i j : Fin d) : ⟪axis i,axis j⟫ = if i = j then 1 else 0 := by
  rw [axis_dot]
  by_cases h : i = j <;> simp [axis, h]

variable (A : Layout d K M D) (w : Word K M D)

noncomputable def direction (i : Fin K) : Space d :=
  (Real.sqrt M)⁻¹ • ∑ a : Fin M, axis (A.cell (i,a,w (i,a)))

lemma dot_direction (i : Fin K) (x : Space d) :
    ⟪direction A w i,x⟫ = (Real.sqrt M)⁻¹ * ∑ a : Fin M, x (A.cell (i,a,w (i,a))) := by
  simp [direction, real_inner_smul_left, sum_inner, axis_dot]

lemma anchor_direction (i j : Fin K) : ⟪axis (A.anchor i),direction A w j⟫ = 0 := by
  simp [direction, real_inner_smul_right, inner_sum, axis_pair, A.sep]

lemma direction_pair (hM : 0 < M) (i j : Fin K) :
    ⟪direction A w i,direction A w j⟫ = if i = j then 1 else 0 := by
  unfold direction
  rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  by_cases h : i = j
  · subst j
    have hn : (0 : ℝ) < M := by positivity
    have he (a : Fin M) : (∑ b : Fin M, ⟪axis (A.cell (i,a,w (i,a))),
        axis (A.cell (i,b,w (i,b)))⟫) = 1 := by
      rw [sum_eq_single a]
      · rw [axis_pair, ite_eq_left rfl]
      · intro b _ hb
        simp [axis_pair, Ne.symm hb]
      · simp
    simp only [inner_sum, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ite_true]
    field_simp
    nlinarith [Real.sq_sqrt hn.le]
  · simp [inner_sum, axis_pair, h]

noncomputable def normal (i : Fin K) := axis (A.anchor i) - direction A w i

lemma normal_sq (hM : 0 < M) (i : Fin K) : ‖normal A w i‖ ^ 2 = 2 := by
  rw [normal, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [axis_pair, direction_pair A w hM, anchor_direction]
  norm_num

noncomputable def rotation := turns (normal A w) univ.toList

lemma rotation_axis (hM : 0 < M) (i : Fin K) :
    rotation A w (axis (A.anchor i)) = direction A w i := by
  have hn : ‖axis (A.anchor i)‖ = ‖direction A w i‖ := by
    have h1 := real_inner_self_eq_norm_sq (axis (A.anchor i))
    have h2 := real_inner_self_eq_norm_sq (direction A w i)
    rw [axis_pair, ite_eq_left rfl] at h1
    rw [direction_pair A w hM, ite_eq_left rfl] at h2
    nlinarith [norm_nonneg (axis (A.anchor i)), norm_nonneg (direction A w i)]
  have he (j : Fin K) (hj : j ≠ i) : ⟪normal A w j,axis (A.anchor i)⟫ = 0 := by
    rw [normal, inner_sub_left, real_inner_comm (axis (A.anchor i)) (direction A w j)]
    simp [axis_pair, hj, anchor_direction]
  have hu (j : Fin K) (hj : j ≠ i) : ⟪normal A w j,direction A w i⟫ = 0 := by
    simp [normal, inner_sub_left, anchor_direction, direction_pair A w hM, hj]
  unfold rotation normal
  simpa using turns_image (fun j => axis (A.anchor j)) (direction A w) i hn he hu
    univ.toList (nodup_toList _)

def eraseSlots (z : Fin s → Fin M) (c : Fin D) : Word K M D :=
  fun ia => if ia.2 ∈ Set.range z then c else w ia

lemma normal_change (z : Fin s → Fin M) (c : Fin D) (i : Fin K) :
    ‖normal A w i - normal A (eraseSlots w z c) i‖ ≤ (Real.sqrt M)⁻¹ * (s * 2) := by
  rw [normal, normal, sub_sub_sub_cancel_left, direction, direction, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let S := univ.image z
  let a := fun j => axis (A.cell (i,j,eraseSlots w z c (i,j))) - axis (A.cell (i,j,w (i,j)))
  have he : ∑ j, a j = ∑ j ∈ S, a j := by
    symm
    apply sum_subset (subset_univ S)
    intro j _ hj
    simp [S] at hj
    simp [a, eraseSlots, Set.mem_range, hj]
  change ‖∑ j, a j‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  have hn (j : Fin d) : ‖axis j‖ = 1 := by simp [axis]
  calc
    _ ≤ ∑ _j ∈ S, (2 : ℝ) := sum_le_sum fun j _ => by
      exact (norm_sub_le _ _).trans (by rw [hn, hn]; norm_num)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : S.card ≤ s := card_image_le.trans_eq (by simp)
      gcongr

lemma rotation_change (hM : 0 < M) (z : Fin s → Fin M) (c : Fin D) (x : Space d) :
    ‖rotation A w x - rotation A (eraseSlots w z c) x‖ ≤
      K * (4 * ((Real.sqrt M)⁻¹ * (s * 2)) * ‖x‖) := by
  simpa [rotation] using turns_close _ _ univ.toList x (normal_sq A w hM)
    (normal_sq A (eraseSlots w z c) hM) _ (normal_change A w z c)

end LongTails.Proofs.MarkovOmission
