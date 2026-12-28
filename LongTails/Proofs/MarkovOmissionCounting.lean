import LongTails.Proofs.MarkovOmissionGate
import LongTails.Proofs.AdamFinitePaths

open Finset
open scoped Classical

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction

variable {d K M D : ℕ} (A : Layout d K M D)

lemma fiber_count (ia : Fin K × Fin M) (F : Word K M D → Prop)
    [∀ w, Decidable (F w)]
    (X : Word K M D → Space d) (R : ℝ)
    (hx : ∀ w, F w → ‖X w‖ ≤ R)
    (hh : ∀ w, F w → cutoff M < |X w (A.cell (ia.1,ia.2,w ia))|)
    (he : ∀ w v, F w → F v → (∀ j, j ≠ ia → w j = v j) → X w = X v) :
    D * (∑ w, if F w then (1 : ℝ) else 0) * (cutoff M)^2 ≤
      Fintype.card (Word K M D) * R^2 := by
  have h (w : Word K M D) :
      (∑ l : Fin D, if F (Function.update w ia l) then (1 : ℝ) else 0) * (cutoff M)^2 ≤ R^2 := by
    by_cases h0 : ∃ l, F (Function.update w ia l)
    · obtain ⟨l,hl⟩ := h0
      let x := X (Function.update w ia l)
      let f : Fin D → Fin d := fun j => A.cell (ia.1,ia.2,j)
      have hf : Function.Injective f := fun _ _ e => congrArg (fun t => t.2.2) (A.cell.injective e)
      rw [sum_mul]
      calc
        _ ≤ ∑ j, (x (f j))^2 := by
          refine sum_le_sum fun j _ => ?_
          split
          · rename_i hj
            have ht := hh _ hj
            rw [← he _ _ hl hj (by intro b hb; simp [hb]), Function.update_self] at ht
            rw [one_mul]
            exact (pow_le_pow_left₀ (by unfold cutoff; positivity) ht.le 2).trans_eq (sq_abs _)
          · rw [zero_mul]; exact sq_nonneg _
        _ ≤ ‖x‖^2 := by
          rw [EuclideanSpace.norm_sq_eq, ← sum_image (f := fun j => (x j)^2) hf.injOn]
          simp only [Real.norm_eq_abs, sq_abs]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) (hx _ hl) 2
    · push Not at h0
      simp [h0, sq_nonneg]
  have hs := sum_le_sum (s := univ) (fun w _ => h w)
  rw [← sum_mul, AdamFinitePaths.sum_coordinate_updates ia (fun w => if F w then (1 : ℝ) else 0),
    Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] at hs
  exact hs

lemma any_count {I W : Type} [Fintype I] [Fintype W] (F : I → W → Prop)
    [∀ i w, Decidable (F i w)] [∀ w, Decidable (∃ i, F i w)]
    (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, a * (∑ w, if F i w then (1 : ℝ) else 0) ≤ b) :
    a * (∑ w, if ∃ i, F i w then (1 : ℝ) else 0) ≤ Fintype.card I * b := by
  have h1 (w : W) : (if ∃ i, F i w then (1 : ℝ) else 0) ≤
      ∑ i, if F i w then (1 : ℝ) else 0 := by
    split
    · rename_i he
      obtain ⟨i, hi⟩ := he
      simpa [hi] using single_le_sum (f := fun i => if F i w then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ i)
    · exact sum_nonneg (fun _ _ => by split <;> norm_num)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun w _ => h1 w)) ha).trans
  rw [sum_comm, mul_sum]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

end LongTails.Proofs.MarkovOmission
