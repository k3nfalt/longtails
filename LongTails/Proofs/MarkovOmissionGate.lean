import LongTails.Proofs.MarkovOmissionSampling
import LongTails.Proofs.MarkovOmissionField

open scoped RealInnerProductSpace Classical
open Finset

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction AbcHardGeometry
variable {d n M D s : ℕ} (A : Layout d (n+1) M D) (w : Word (n+1) M D)

noncomputable def cutoff (M : ℕ) := (Real.sqrt M)⁻¹ / 16

noncomputable def slots (x : Space d) (i : Fin (n+1)) (a : Fin M) :=
  x (A.cell (i,a,w (i,a)))

lemma slots_sq (x : Space d) (i : Fin (n+1)) :
    ∑ a, (slots A w x i a)^2 ≤ ‖x‖^2 := by
  let f := fun a => A.cell (i,a,w (i,a))
  have hf : Function.Injective f := by
    intro a b e
    exact congrArg (fun t => t.2.1) (A.cell.injective e)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ a, x (f a)^2 ≤ _
  rw [← sum_image (f := fun j => (x j)^2) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma slots_total (hM : 0 < M) (x : Space d) (i : Fin (n+1)) :
    Real.sqrt M * |project A w x i| ≤ ∑ a, |slots A w x i a| := by
  rw [project_eq A w hM, dot_direction, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt M)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact abs_sum_le_sum_abs _ _

lemma small_slots (hM : 0 < M) (x : Space d) (i : Fin (n+1))
    (h : ∀ a, |slots A w x i a| ≤ cutoff M) :
    |project A w x i| ≤ 1/16 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt M)
  apply (slots_total A w hM x i).trans
  apply (sum_le_sum (fun a _ => h a)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cutoff]
  have hm : 0 < Real.sqrt M := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg M)]

def blocked (c : Fin D) (x : Space d) (z : Fin s → Fin M) (i : Fin (n+1)) :=
  1/4 < |project A (eraseSlots w z c) x i| ∧ misses (slots A w x i) (cutoff M) z

noncomputable def masked (c : Fin D) (x : Space d) (z : Fin s → Fin M) : Space d :=
  if ‖x‖ ≤ 2 * radius n ∧ ∃ i, blocked A w c x z i then 0
  else force A (eraseSlots w z c) x

lemma proj_change (hM : 0 < M) (z : Fin s → Fin M) (c : Fin D)
    (x : Space d) (i : Fin (n+1))
    (h : ‖x‖ ≤ 2 * radius n)
    (ht : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16) :
    |project A w x i - project A (eraseSlots w z c) x i| ≤ 1/16 := by
  rw [project_eq A w hM, project_eq A _ hM, ← inner_sub_left]
  have he := normal_change A w z c i
  rw [normal, normal, sub_sub_sub_cancel_left, norm_sub_rev] at he
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul he h (norm_nonneg _) (by positivity)).trans ht)

lemma block_count (hM : 0 < M) (c : Fin D) (x : Space d) (i : Fin (n+1))
    (h : ‖x‖ ≤ 2 * radius n)
    (ht : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16) :
    (s : ℝ) * Fintype.card {z : Fin s → Fin M // blocked A w c x z i} ≤
      256 * (2 * radius n)^2 * Fintype.card (Fin s → Fin M) := by
  by_cases e : ∃ z : Fin s → Fin M, blocked A w c x z i
  · obtain ⟨z,hz⟩ := e
    have hr := proj_change A w hM z c x i h ht
    have hp : 1/8 ≤ |project A w x i| := by
      linarith [hz.1, abs_sub_abs_le_abs_sub (project A (eraseSlots w z c) x i)
        (project A w x i), abs_sub_comm (project A w x i) (project A (eraseSlots w z c) x i)]
    have ht' : (M : ℝ) * cutoff M + Real.sqrt M / 16 ≤ ∑ a, |slots A w x i a| := by
      apply le_trans _ (slots_total A w hM x i)
      apply le_trans _ (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
      unfold cutoff
      field_simp
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg M)]
    have hh := rare_miss (s := s) (slots A w x i) (2 * radius n) (cutoff M)
      hM (by unfold cutoff; positivity)
      ((slots_sq A w x i).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)) ht'
    refine le_trans ?_ hh
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    exact Fintype.card_le_of_injective (fun z => ⟨z.val,z.property.2⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun z : {z : Fin s → Fin M // misses (slots A w x i) (cutoff M) z} => z.val) h))
  · have : IsEmpty {z : Fin s → Fin M // blocked A w c x z i} :=
      ⟨fun z => e ⟨z.val,z.property⟩⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    positivity

def hidden (r : ℕ) (z : Fin s → Fin M) (ia : Fin (n+1) × Fin M) :=
  r < ia.1.val ∨ (r = ia.1.val ∧ ia.2 ∈ Set.range z)

def quiet (r : ℕ) (z : Fin s → Fin M) (x : Space d) :=
  ∀ ia, hidden (n := n) r z ia → |slots A w x ia.1 ia.2| ≤ cutoff M

lemma quiet_mask (hM : 0 < M) (c : Fin D) (x : Space d)
    (z : Fin s → Fin M) (r : ℕ) (h : ‖x‖ ≤ 2 * radius n)
    (ht : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16)
    (hq : quiet A w r z x) (i : Fin (n+1)) (hi : r < i.val) :
    |project A (eraseSlots w z c) x i| ≤ 1/4 := by
  have hu := small_slots A w hM x i (fun a => hq (i,a) (.inl hi))
  have hv := proj_change A w hM z c x i h ht
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith

lemma masked_congr (hM : 0 < M) (c : Fin D) (x : Space d)
    (z : Fin s → Fin M) (r : ℕ)
    (ht : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16)
    (v : Word (n+1) M D) (he : ∀ ia, ¬hidden (n := n) r z ia → w ia = v ia)
    (hw : quiet A w r z x) (hv : quiet A v r z x) :
    masked A w c x z = masked A v c x z := by
  by_cases hx : ‖x‖ ≤ 2 * radius n
  · have hp (i : Fin (n+1)) (hi : i.val ≤ r) (a : Fin M) :
        eraseSlots w z c (i,a) = eraseSlots v z c (i,a) := by
      simp only [eraseSlots]
      split
      · rfl
      · rename_i ha
        apply he
        exact fun e => e.elim (not_lt.mpr hi) (fun h => ha h.2)
    have proj (i : Fin (n+1)) (hi : i.val ≤ r) :
        project A (eraseSlots w z c) x i = project A (eraseSlots v z c) x i := by
      rw [project_eq A _ hM, project_eq A _ hM, dot_direction, dot_direction]
      simp only [hp i hi]
    have heq (i : Fin (n+1)) : blocked A w c x z i ↔ blocked A v c x z i := by
      rcases lt_trichotomy i.val r with hi | hi | hi
      · have hs : slots A w x i = slots A v x i := by
          funext a
          unfold slots
          rw [he (i,a) (by simp only [hidden]; omega)]
        rw [blocked, blocked, hs, proj i hi.le]
      · have hm : misses (slots A w x i) (cutoff M) z :=
          fun j => hw (i,z j) (.inr ⟨hi.symm, j, rfl⟩)
        have hm' : misses (slots A v x i) (cutoff M) z :=
          fun j => hv (i,z j) (.inr ⟨hi.symm, j, rfl⟩)
        simp only [blocked, hm, hm', proj i hi.le]
      · simp only [blocked, not_lt.mpr (quiet_mask A w hM c x z r hx ht hw i hi),
          not_lt.mpr (quiet_mask A v hM c x z r hx ht hv i hi), false_and]
    simp only [masked, hx, true_and, exists_congr heq]
    split
    · rfl
    · rename_i hno
      have hs (i : Fin (n+1)) (hi : r ≤ i.val) :
          |project A (eraseSlots v z c) x i| ≤ 1/4 := by
        rcases hi.eq_or_lt with h | h
        · exact le_of_not_gt fun hl => hno ⟨i,hl,fun j => hv (i,z j) (.inr ⟨h,j,rfl⟩)⟩
        · exact quiet_mask A v hM c x z r hx ht hv i h
      apply force_prefix A _ hM _ x r hp _ hs
      intro i hi
      rcases hi.eq_or_lt with h | h
      · rw [proj i h.ge]; exact hs i hi
      · exact quiet_mask A w hM c x z r hx ht hw i h
  · simp [masked, hx, force_outside A _ x (le_of_not_ge hx)]

end LongTails.Proofs.MarkovOmission
