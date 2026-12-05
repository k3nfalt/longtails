import LongTails.Proofs.SeparableLogisticThreeSampleUniform

namespace LongTails.Proofs.SeparableLogisticWindowBudget

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

noncomputable def divisor (c H : ℝ) :=
  let A := min c H
  let D := 10^10*exp (2*10^31)
  if c*exp 100 ≤ A^2 ∧ D ≤ log A then (10:ℝ)^102 else exp (10*D)

lemma positive (c H : ℝ) : 0 < divisor c H := by
  unfold divisor; dsimp only; split
  · norm_num
  · exact exp_pos _

lemma core {p : Params} (I : Instance p) (rp : 0 < p.R) (gp : 0 < p.γ) (ep : 0 < p.ε)
    (eu : p.ε < log 2) (hn : (p.n:ℕ)=3) {η : ℝ} (rate : 0 < η) (t : ℕ) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    33/4+1/10^6 ≤ c → c ≤ max H (H^2/exp 100) →
    t ≤ ⌊c*min H (c*(1+log (max 1 (H/c))))/divisor c H⌋₊ →
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c H big window price
  unfold divisor at price
  dsimp only at price
  split at price
  next h =>
    apply SeparableLogisticThreeSampleProfile.hard I rp gp ep eu rate t
    unfold SeparableLogisticThreeSampleProfile.count
    dsimp only
    rw [ite_eq_left ⟨hn,h⟩]
    exact price
  next =>
    apply SeparableLogisticThreeSampleUniform.hard I rp gp ep eu hn rate t big window
    have id : 10*(10^10*exp (2*(10:ℝ)^31))=10^11*exp (2*10^31) := by ring
    rw [id] at price
    exact price

end LongTails.Proofs.SeparableLogisticWindowBudget
