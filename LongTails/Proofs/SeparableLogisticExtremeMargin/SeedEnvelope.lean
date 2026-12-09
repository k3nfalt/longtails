import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SeedEnvelope

lemma increment {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) : Real.exp x≤1+3*x := by
  have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  have he : Real.exp x≤3 := (Real.exp_le_exp.mpr hx.2).trans (le_of_lt Real.exp_one_lt_three)
  nlinarith only [H,mul_le_mul_of_nonneg_left he hx.1]

lemma bound {h A : ℝ} (hA : 0≤h) (hc : h*Real.exp (-A)≤1) (z b : ℕ→ℝ) (T : ℕ)
    (hz : z 0=0) (hbase : ∀ j<T,A≤b j)
    (hstep : ∀ j<T,z (j+1)=z j+h*Real.sigmoid (-(b j+z j))) :
    ∀ j≤T,0≤z j ∧ z j≤Real.log (1+3*h*Real.exp (-A)*(j:ℝ)) := by
  have hz' : ∀ j≤T,0≤z j ∧ Real.exp (z j)≤1+3*h*Real.exp (-A)*(j:ℝ) := by
    intro j
    induction j with
    | zero => intro _;simp [hz]
    | succ j ih =>
      intro hj
      have hj' : j<T := by omega
      obtain ⟨z0,old⟩ := ih (by omega)
      let s := h*Real.sigmoid (-(b j+z j))
      have hs : 0 ≤ s := mul_nonneg hA (Real.sigmoid_nonneg _)
      have sig (y : ℝ) : Real.sigmoid y≤Real.exp y := by
        rw [Real.sigmoid_def,inv_le_iff_one_le_mul₀ (by positivity)]
        rw [mul_add,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero]
        linarith only [Real.exp_pos y]
      have hs₁ : s≤1 := (mul_le_mul_of_nonneg_left ((sig _).trans (Real.exp_le_exp.mpr (by linarith only [hbase j hj',z0]))) hA).trans hc
      have hsc : Real.exp (z j)*s≤h*Real.exp (-A) := by
        have heq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sig (-(b j+z j))) hA) (Real.exp_pos (z j)).le
        calc _ ≤ Real.exp (z j)*(h*Real.exp (-(b j+z j))) := heq
             _ = h*Real.exp (-b j) := by rw [mul_left_comm,←Real.exp_add,show z j+ -(b j+z j)= -b j by ring]
             _ ≤ h*Real.exp (-A) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hbase j hj'])) hA
      rw [hstep j hj']
      constructor
      · exact add_nonneg z0 hs
      · rw [Real.exp_add,Nat.cast_succ]
        have H := mul_le_mul_of_nonneg_left (increment ⟨hs,hs₁⟩) (Real.exp_pos (z j)).le
        change Real.exp (z j)*Real.exp s≤_
        nlinarith only [H,hsc,old]
  intro j hj
  have H := hz' j hj
  exact ⟨H.1,(Real.le_log_iff_exp_le (by positivity)).mpr H.2⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SeedEnvelope
