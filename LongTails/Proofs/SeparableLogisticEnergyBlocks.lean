import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LongTails.Proofs.SeparableLogisticEnergyBlocks

noncomputable def accum (a : ℕ → ℝ) (t : ℕ) := ∑ i ∈ Finset.range t,a i

lemma accum_succ (a : ℕ → ℝ) (t : ℕ) : accum a (t+1)=accum a t+a t :=
  Finset.sum_range_succ _ _

lemma accum_mono {a : ℕ → ℝ} (ha : ∀ t,0 ≤ a t) : Monotone (accum a) := by
  apply monotone_nat_of_le_succ
  intro t; rw [accum_succ]; linarith only [ha t]

noncomputable def start (a E : ℕ → ℝ) (z : ℝ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if z<a t ∨ z^2 ≤ E (t+1)-E (start a E z t) then t+1 else start a E z t

lemma start_le (a E : ℕ → ℝ) (z : ℝ) (t : ℕ) : start a E z t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih => unfold start; split <;> omega

lemma retained (a E : ℕ → ℝ) {z : ℝ} (hz : 0<z) (t : ℕ) :
    E t-E (start a E z t)<z^2 ∧ ∀ i,start a E z t ≤ i → i<t → a i ≤ z := by
  induction t with
  | zero => simp [start,sq_pos_of_pos hz]
  | succ t ih =>
    rw [start]
    split
    · exact ⟨by simpa using sq_pos_of_pos hz,fun i h₁ h₂ => by omega⟩
    · rename_i h
      push Not at h
      refine ⟨h.2,?_⟩
      intro i his hit
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hit) with rfl|hit
      · exact h.1
      · exact ih.2 _ his hit

lemma active {a E : ℕ → ℝ} {z : ℝ} (hz : 0<z) (t : ℕ) (ha : a t ≤ z) :
    a (start a E z t) ≤ z := by
  rcases eq_or_lt_of_le (start_le a E z t) with h|h
  · rwa [h]
  · exact (retained a E hz t).2 _ le_rfl h

noncomputable def cuts (a E : ℕ → ℝ) (z : ℝ) (T : ℕ) :=
  ∑ t ∈ Finset.range T,if z<a t ∨ z^2 ≤ E (t+1)-E (start a E z t) then (1:ℝ) else 0

noncomputable def charge (a e : ℕ → ℝ) (z : ℝ) (t : ℕ) :=
  if z<a t then z^2 else e t

lemma cuts_cost (a e : ℕ → ℝ) (he : ∀ t,0 ≤ e t) (z : ℝ) (T : ℕ) :
    z^2*cuts a (accum e) z T+(accum e T-accum e (start a (accum e) z T)) ≤
      accum (charge a e z) T := by
  let E := accum e
  have hm := accum_mono he
  induction T with
  | zero => simp [start,cuts,accum]
  | succ t ih =>
    have hD : 0 ≤ E t-E (start a E z t) := sub_nonneg.mpr (hm (start_le a E z t))
    change z^2*cuts a E z t+(E t-E (start a E z t)) ≤ _ at ih
    change z^2*cuts a E z (t+1)+(E (t+1)-E (start a E z (t+1))) ≤ _
    rw [show cuts a E z (t+1)=cuts a E z t+
        (if z<a t ∨ z^2 ≤ E (t+1)-E (start a E z t) then 1 else 0) from Finset.sum_range_succ _ _,
      accum_succ,start]
    have heq : E (t+1)=E t+e t := accum_succ _ _
    by_cases h : z<a t
    · simp only [charge,ite_eq_left h,ite_eq_left (Or.inl h),sub_self,add_zero]
      nlinarith only [ih,hD]
    · simp only [charge,ite_false,false_or,show (z<a t)=False from propext (iff_false_intro h)]
      split
      · rename_i hcut
        simp only [sub_self,add_zero]
        nlinarith only [ih,hcut,heq]
      · simp only [add_zero]; linarith only [ih,heq]

lemma cut_bound (a e : ℕ → ℝ) (he : ∀ t,0 ≤ e t) {z : ℝ} (hz : 0<z) (T : ℕ) :
    z*cuts a (accum e) z T ≤ accum (fun t => charge a e z t/z) T := by
  have he' := cuts_cost a e he z T
  have hd := accum_mono he (start_le a (accum e) z T)
  rw [show accum (fun t => charge a e z t/z) T=accum (charge a e z) T/z from
    by simp only [accum,div_eq_mul_inv,Finset.sum_mul],le_div_iff₀ hz]
  nlinarith only [he',hd]

end LongTails.Proofs.SeparableLogisticEnergyBlocks
