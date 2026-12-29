import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.TemplateLowerBound
import LongTails.Proofs.SeparableLogisticSquare
import LongTails.Proofs.SeparableLogisticHardInstance
import LongTails.Proofs.SeparableLogisticCoarseInstance

open MeasureTheory OracleTemplate
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticHardInstance
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticLowerExecution

noncomputable def exactOracle {p : Params} (D : Instance p) : Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer D.val q.2

lemma misses {p : Params} (D : Instance p) (η : ℝ) (w₀ : Point p) (b : Fin 1 → ℕ)
    (hf : p.ε < loss D.val ((stoppedStep D.val η)^[b 0] w₀)) :
    let O := exactOracle D
    let A := gd p η w₀
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    ¬ spec.successful p D out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => by fin_cases i; rfl
  have hO : spec.admissible p D (exactOracle D) := fun _ _ _ => rfl
  dsimp only
  intro hh
  change ∀ᵐ s ∂((gd p η w₀).law : Measure _).prod ((exactOracle D).law : Measure _),
    loss D.val (execute (exactOracle D) (gd p η w₀) b s.1 s.2) ≤ p.ε at hh
  obtain ⟨s,hs⟩ := hh.exists
  change loss D.val (execute (exactOracle D) (gd p η w₀) b s.1 s.2) ≤ p.ε at hs
  rw [hb] at hs
  have he := congrArg (loss D.val) (execute_stopped p D η _ hO (b 0) w₀ s.1 s.2)
  exact hf.not_ge (he.symm.le.trans hs)

lemma profile_floor {n ε R γ : ℝ} (hn : 0 ≤ n) (hε : 0 < ε) (he : ε ≤ 1/512)
    (hR : 0 < R) (hγ : 0 < γ) :
    ⌊(R/γ)^2*min n (Real.log (2/ε)/ε)/2^35⌋₊ ≤
      ⌊min n (Real.log (1/(16*ε))/ε)/(17179869184*(γ/R)^2)⌋₊ := by
  have hlog : Real.log (2/ε) ≤ 2*Real.log (1/(16*ε)) := by
    change Real.log (2/ε) ≤ ((2:ℕ):ℝ)*_
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_pow,one_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he hε.le]
  have hmin : min n (Real.log (2/ε)/ε) ≤ 2*min n (Real.log (1/(16*ε))/ε) := by
    by_cases h : n ≤ Real.log (1/(16*ε))/ε
    · rw [min_eq_left h]
      linarith only [min_le_left n (Real.log (2/ε)/ε),hn]
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right _ _).trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog hε.le)
  apply Nat.floor_le_floor
  rw [show (R/γ)^2=1/(γ/R)^2 by field_simp]
  have hg : 0 < (γ/R)^2 := by positivity
  field_simp
  rw [mul_comm ε 16]
  linarith

end LongTails.Proofs.SeparableLogisticLowerExecution
