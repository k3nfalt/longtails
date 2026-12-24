import LongTails.Setups.SeparableLogisticLossSGD
import LongTails.Proofs.SgdExecution
import LongTails.Proofs.SeparableLogisticSGDSlowDrift

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDExecution

open LongTails.Setups.SeparableLogisticLossSGD
open LongTails.Proofs.SeparableLogisticSGDSlowDrift

lemma sgd_step_eq {p : Params} (D : Data p) (η : ℝ) (i : Fin p.n) (w : Point p) :
    w - η • exampleGradient D i w =
      w + (η * Real.sigmoid (-⟪w, signed D i⟫)) • signed D i := by
  simp [exampleGradient, mul_smul, sub_eq_add_neg]

lemma advance_sgd_eq {p : Params} (D : Data p) (η : ℝ) (idx : ℕ → Fin p.n) (K call : ℕ) :
    StochasticGradient.advance
      (fun k (w : Point p) => w - η • exampleGradient D (idx k) w) K call
        (iterate η (signed D) idx call) =
      iterate η (signed D) idx (call + K) := by
  induction K generalizing call with
  | zero => rfl
  | succ K ih =>
    rw [StochasticGradient.advance, sgd_step_eq]
    change StochasticGradient.advance _ K (call + 1) (iterate η (signed D) idx (call + 1)) = _
    rw [ih]
    congr 1
    omega

lemma execute_sgd_eq_iterate (p : Params) (D : Data p) (η : ℝ)
    (O : Oracle (Point p) (Point p)) (index : (k : ℕ) → O.Seed k → Fin p.n)
    (hO : ∀ history q seed,
      O.answer history q seed = exampleGradient D (index history.length seed) q.2)
    (K : ℕ) (ξ : (k : ℕ) → O.Seed k) :
    execute O (sgd p η) (fun _ => K) () ξ =
      iterate η (signed D) (fun k => index k (ξ k)) K := by
  rw [StochasticGradient.execute_advance_of_answer O (sgd p η) K () ξ
    (fun k q => exampleGradient D (index k (ξ k)) q.2) (fun history q => hO history q _)]
  have h := advance_sgd_eq D η (fun k => index k (ξ k)) K 0
  simpa [sgd, iterate] using h

end LongTails.Proofs.SeparableLogisticSGDExecution
