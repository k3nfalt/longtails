import LongTails.Algorithms.SeparableLogisticPublicCertificate
import LongTails.Proofs.Execution

open MeasureTheory OracleTemplate
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate

namespace LongTails.Proofs.SeparableLogisticPublicExecution

noncomputable def stoppedStep (p : Params) (η : ℝ) (w : Point p) : Point p :=
  (gd p η).update w (answer p w)

lemma execute_stopped (p : Params) (η : ℝ) (O : Oracle (Point p) (Point p × Bool))
    (hO : spec.admissible p () O) (k : ℕ) (s : (gd p η).Seed) (ξ : (i : ℕ) → O.Seed i) :
    execute O (gd p η) (fun _ => k) s ξ = (stoppedStep p η)^[k] 0 := by
  rw [execute_eq_of_answer_eq O (answer p) (fun h q s => hO h (0,q) s)]
  exact execute_iterate (answer p) (gd p η) k s

lemma stopped_iff (p : Params) (η : ℝ) (k : ℕ) (z : Point p) :
    loss p ((stoppedStep p η)^[k] z) ≤ p.ε ↔ ∃ j ≤ k, loss p ((next p η)^[j] z) ≤ p.ε := by
  classical
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    by_cases h : loss p z ≤ p.ε
    · have hf : stoppedStep p η z = z := by simp [stoppedStep,gd,answer,h]
      have hs := Function.iterate_fixed hf (k+1)
      exact ⟨fun _ => ⟨0,Nat.zero_le _,by simpa using h⟩,fun _ => by simpa only [hs] using h⟩
    · have he : stoppedStep p η z = next p η z := by simp [stoppedStep,gd,answer,h,next]
      rw [Function.iterate_succ_apply,he,ih]
      constructor
      · rintro ⟨j,hj,hh⟩
        exact ⟨j+1,Nat.succ_le_succ hj,by simpa only [Function.iterate_succ_apply] using hh⟩
      · rintro ⟨(_ | j),hj,hh⟩
        · exact False.elim (h (by simpa using hh))
        · exact ⟨j,by omega,by simpa only [Function.iterate_succ_apply] using hh⟩

noncomputable def exactOracle (p : Params) : Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer p q.2

lemma failure (p : Params) (η : ℝ) (b : Fin 1 → ℕ)
    (hm : ∀ j ≤ b 0, p.ε < loss p ((next p η)^[j] 0)) :
    let O := exactOracle p
    let A := gd p η
    let out := fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A b s.1 s.2
    ¬ spec.successful p () out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  dsimp only
  intro hs
  change ∀ᵐ s ∂((gd p η).law : Measure _).prod ((exactOracle p).law : Measure _),
    loss p (execute (exactOracle p) (gd p η) b s.1 s.2) ≤ p.ε at hs
  obtain ⟨s,hs⟩ := hs.exists
  change loss p (execute (exactOracle p) (gd p η) b s.1 s.2) ≤ p.ε at hs
  have hb : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  have he := execute_stopped p η (exactOracle p) (fun _ _ _ => rfl) (b 0) s.1 s.2
  rw [hb,he] at hs
  obtain ⟨j,hj,hh⟩ := (stopped_iff p η _ 0).mp hs
  exact (hm j hj).not_ge hh

end LongTails.Proofs.SeparableLogisticPublicExecution
