import LongTails.Proofs.SeparableLogisticPlaneHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPlaneHorizon
open LongTails.Proofs.SeparableLogisticPlanePath
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRareGeometry

namespace LongTails.Proofs.SeparableLogisticCoarseInstance

lemma exists_coarse (p : Params) (hn : 2 ≤ (p.n : ℕ)) (hγ : 0 < p.γ) (hR : 0 < p.R)
    (hg : p.γ/p.R ≤ 1/8) (he : p.ε < Real.log 2) (hε : 0 < p.ε)
    (η : ℝ) (hη : 0 < η) (t : ℕ)
    (ht : (t : ℝ) ≤ (Real.log 2-p.ε)*(p.R/p.γ)^2/1048576) :
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  obtain ⟨k,r,hk,hs,hm,hsum⟩ := balanced_counts p.n hn
  let e : Fin 2 ↪ Fin p.n := Fin.castLEEmb hn
  let index : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let m := (k : ℝ)/p.n
  let α := (r : ℝ)/p.n
  change 1/3 ≤ m at hm
  change 2*m+α=1 at hsum
  have hα : 0 ≤ α := by dsimp [α]; positivity
  let A := Real.sqrt (p.R^2-p.γ^2)
  have hg' := (div_le_iff₀ hR).mp hg
  have hsq := pow_le_pow_left₀ hγ.le hg' 2
  have hpos : 0 < p.R^2-p.γ^2 := by nlinarith [sq_pos_of_pos hR]
  have hA : 0 < A := Real.sqrt_pos.mpr hpos
  have heq : p.γ^2+A^2=p.R^2 := by dsimp only [A]; rw [Real.sq_sqrt hpos.le]; ring
  have htime (j : ℕ) (hj : j ≤ t) : 1048576*j*p.γ^2 ≤ (Real.log 2-p.ε)*p.R^2 := by
    have h := (Nat.cast_le.mpr hj : (j : ℝ) ≤ t).trans ht
    rw [div_pow] at h
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).mp
    convert (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1048576)) using 1; ring
  have make (b : ℝ) (hb : 0 < b) (hab : b ≤ A)
      (miss : ∀ j ≤ t, p.ε < value p.γ A b m α (orbit p.γ A b m α η j)) :
      ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
    let D := rows index e p.γ A b
    refine ⟨⟨D,margin_rows index e hk hγ.le hA hb,radius_rows index e hk hR hb.le hab heq⟩,?_⟩
    have hf (j : ℕ) (hj : j ≤ t) : p.ε < loss D ((step D η)^[j] 0) := by
      change p.ε < loss (rows index e p.γ A b) _
      rw [actual_path index e p.γ A b η j,plane_loss]
      exact miss j hj
    change p.ε < loss D ((stoppedStep D η)^[t] 0)
    rw [stopped_of_miss D η t (fun j hj => hf j hj.le)]
    exact hf t le_rfl
  by_cases hstep : η*p.R^2 ≤ 262144
  · apply make A hA le_rfl
    intro j hj
    apply lt_of_lt_of_le _ (balanced_value (a := A) hγ.le (by linarith : 0 ≤ m) hα hsum hη.le j)
    have hj' := htime j hj
    have hprod := mul_le_mul_of_nonneg_left hj' hη.le
    have hδ := mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr he.le)
    nlinarith
  · let b := A/2
    have hb : 0 < b := by dsimp [b]; positivity
    have hab : 2*b=A := by dsimp [b]; ring
    have hc : p.R^2 ≤ 16*(m*b^2) := by
      have hmul := mul_le_mul_of_nonneg_right hm (sq_nonneg b)
      dsimp only [b] at hmul ⊢
      nlinarith [sq_pos_of_pos hR]
    have hkappa : 8192 ≤ η*m*b^2 := by nlinarith [mul_le_mul_of_nonneg_left hc hη.le]
    apply make b hb (by linarith)
    intro j hj
    rw [← hab]
    apply he.trans_le (unbalanced_value hγ hb hm hα hsum hη hkappa j ?_)
    have hj' := htime j hj
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hz := mul_le_mul_of_nonneg_right (show Real.log 2-p.ε ≤ 1 by linarith) (sq_nonneg p.R)
    nlinarith

end LongTails.Proofs.SeparableLogisticCoarseInstance
