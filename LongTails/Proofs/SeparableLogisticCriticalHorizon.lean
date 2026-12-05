import LongTails.Proofs.SeparableLogisticCriticalPath

open LongTails.Proofs.SeparableLogisticCriticalPath
open LongTails.Proofs.SeparableLogisticCriticalCount
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticCriticalHorizon

variable {n : ℕ} [NeZero n]

lemma term_le_weight {s : ℝ} (hs : 0 ≤ s) : term s ≤ 2*Real.sigmoid (-s) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-s) by positivity)
  have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [term,sigmoid_eq]
  apply le_trans (by linarith : Real.log (1+Real.exp (-s)) ≤ Real.exp (-s))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-s)).le]

lemma finish {ε h θ : ℝ} (he : 0 < ε) (hscale : Real.log (1/ε) ≤ h*θ)
    (z : Fin n → ℝ) (hh : 0 ≤ h) (hz : ∀ i, θ ≤ z i) :
    avg Finset.univ (fun i => term (h*z i)) ≤ ε := by
  apply avg_le he.le
  intro i _
  have hx := hscale.trans (mul_le_mul_of_nonneg_left (hz i) hh)
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg hx)
  rw [Real.exp_neg (Real.log (1/ε)),Real.exp_log (by positivity),one_div,inv_inv] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-(h*z i)) by positivity)
  unfold term
  linarith

lemma reaches {β h ε u a : ℝ} (he : 0 < ε) (hβ : 0 ≤ β) (hβ' : β ≤ 1/50)
    (hh : 0 < h) (hu : 0 ≤ u) (hu' : u ≤ 1/1000) (ha : 0 ≤ a) (ha' : a ≤ ε/100)
    (hexp : Real.exp (-(h/128)) ≤ a)
    (hfinish : Real.log (1/ε) ≤ h*min (1/128) (ε/8))
    (T : ℕ) (hT : 3*n*β+6*n*u+2 ≤ T) (hau : (T+1 : ℝ)*a ≤ u)
    (G : Fin n → Fin n → ℝ) (z : ℕ → Fin n → ℝ) (A : Finset (Fin n))
    (hinit : ∀ i,-β/2 ≤ z 0 i) (hinit' : ∀ i ∉ A,1/16 ≤ z 0 i)
    (hg : ∀ j i,-β ≤ G j i) (hw : ∀ j ∈ A,∀ i ∈ A,1/3 ≤ G j i)
    (hstep : ∀ t i,z (t+1) i=z t i+avg Finset.univ (fun j => probability h z t j*G j i)) :
    ∃ t ≤ T+1, avg Finset.univ (fun i => term (h*z t i)) ≤ ε := by
  classical
  by_contra! fail
  let S := accum A h z
  let E := accum Aᶜ h z
  let neg := fun t => ∃ i ∈ A,z t i<0
  have lower := scores_lower G z A β h hg hw hstep
  have strong (t : ℕ) (ht : S t+E t ≤ 5/2) (i) (hi : i ∉ A) : 1/128 ≤ z t i := by
    have h₁ := (lower t i).1
    change z 0 i-β*(S t+E t) ≤ _ at h₁
    nlinarith only [hinit' i hi,h₁,mul_le_mul_of_nonneg_left ht hβ,hβ']
  have ghost (t : ℕ) (ht : S t+E t ≤ 5/2) : avg Aᶜ (probability h z t) ≤ a := by
    apply avg_le ha
    intro i hi
    have h₁ := strong t ht i (Finset.mem_compl.mp hi)
    apply (sigmoid_neg_le_exp _).trans
    exact (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h₁ hh.le])).trans hexp
  have hp (t : ℕ) (i : Fin n) : 0 ≤ probability h z t i := Real.sigmoid_nonneg _
  apply horizon (by exact_mod_cast NeZero.pos n) hβ hβ' hu hu' ha hau hT S E neg
      (by simp [S,accum]) (by simp [E,accum])
  · intro t
    change accum A h z (t+1) ≤ _
    rw [accum_succ]
    exact add_le_add_right (avg_le (A := A) (q := probability h z t) (by norm_num) (fun i _ => Real.sigmoid_le_one _)) _
  · intro t _ hspace
    change accum Aᶜ h z (t+1) ≤ _
    rw [accum_succ]
    exact add_le_add_right (ghost t hspace) _
  · rintro t _ ⟨i,hi,hn⟩
    have hl := (lower t i).2 hi
    change z 0 i+S t/3-β*E t ≤ _ at hl
    have hE : 0 ≤ E t := Finset.sum_nonneg (fun j _ => avg_nonneg Aᶜ _ (hp j))
    nlinarith [hinit i,mul_le_mul_of_nonneg_right (show β ≤ 1 by linarith) hE]
  · rintro t _ ⟨i,hi,hn⟩
    change S t+_ ≤ accum A h z (t+1)
    rw [accum_succ]
    apply add_le_add_right
    apply large_mass (hp t) hi
    change 1/2 ≤ Real.sigmoid (-(h*z t i))
    have hmono := Real.sigmoid_strictMono.monotone (show 0 ≤ -(h*z t i) by nlinarith [mul_neg_of_pos_of_neg hh hn])
    simpa only [Real.sigmoid_zero,one_div] using hmono
  · intro t ht hspace hspace' hnon
    have hpos (i : Fin n) : 0 ≤ z t i := by
      by_cases hi : i ∈ A
      · exact le_of_not_gt (fun hh => hnon ⟨i,hi,hh⟩)
      · linarith [strong t hspace i hi]
    have hmass : ε < 2*avg Finset.univ (probability h z t) := by
      apply (fail t (by omega)).trans_le
      unfold avg
      rw [← mul_div_assoc,Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      exact term_le_weight (mul_nonneg hh.le (hpos i))
    rw [← split_avg A] at hmass
    have hA : ε/2-a < avg A (probability h z t) := by linarith [ghost t hspace]
    apply (fail (t+1) (by omega)).not_ge
    apply finish he hfinish _ hh.le
    intro i
    by_cases hi : i ∈ A
    · apply (min_le_right _ _).trans
      rw [hstep,← split_avg A]
      have hw' := weighted_lower A _ (fun j => G j i) (1/3) (hp t) (fun j hj => hw j hj i hi)
      have hg' := weighted_lower Aᶜ _ (fun j => G j i) (-β) (hp t) (fun j _ => hg j i)
      have hc := avg_nonneg Aᶜ _ (hp t)
      nlinarith only [he,hA,ha',hw',hg',ghost t hspace,hpos i,
        mul_le_mul_of_nonneg_right (show β ≤ 1 by linarith) hc]
    · exact (min_le_left _ _).trans (strong (t+1) hspace' i hi)

end LongTails.Proofs.SeparableLogisticCriticalHorizon
