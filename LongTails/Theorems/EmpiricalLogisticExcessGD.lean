import LongTails.Setups.EmpiricalLogisticExcessGD
import LongTails.Proofs.EmpiricalLogisticPositive

open MeasureTheory
open LongTails.Setups.EmpiricalLogisticExcessGD
open LongTails.Proofs.EmpiricalLogisticExcess
open LongTails.Algorithms.EmpiricalLogisticExcessGD

namespace OracleTemplate.EmpiricalLogisticExcessGD

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  if p.γ = 0 then 0 else
    let c := (p.R / p.γ)^2
    let H := 1 / Real.sqrt p.ε
    let M := Real.log (2 / p.ε) / p.ε
    let Δ := Real.log 2 - p.ε
    ⌈2^17 * c * Δ * min (max (p.n : ℝ) H) M⌉₊

theorem result : Convergence LongTails.Setups.EmpiricalLogisticExcessGD.spec
    budget := by
  refine ⟨algorithm, ?_, ?_⟩
  · rintro p ⟨hp, hf, _⟩ D O hO
    change LongTails.Setups.SeparableLogisticLossGD.Params at p
    change LongTails.Setups.SeparableLogisticLossGD.Instance p at D
    change Oracle (LongTails.Setups.SeparableLogisticLossGD.Point p)
      (LongTails.Setups.SeparableLogisticLossGD.Point p × Bool) at O
    apply Filter.Eventually.of_forall
    intro ω
    change excess (p := p) D.val (execute O (LongTails.Setups.SeparableLogisticLossGD.gd p
      (stepSize p)) (budget p) ω.1 ω.2) ≤ p.ε
    have hx := LongTails.Proofs.SeparableLogisticExecution.execute_stopped p D
      (stepSize p) O hO (budget p (0 : Fin 1)) ω.1 ω.2
    apply le_trans (congrArg (excess D.val) hx).le
    by_cases hg : p.γ = 0
    · simp only [budget, hg, ite_true, Function.iterate_zero, id_eq]
      rcases hf with h | h | h
      · exact (ne_of_gt h hg).elim
      · rw [zero_radius _ (D.property.2.trans h)]
        exact hp.1.le
      · have hl := zero_floor D.val (D.property.1.trans hg)
        dsimp only [excess]
        rw [loss_zero]
        change (1 - 1 / (p.n : ℝ)) * Real.log 2 ≤ p.ε at h
        rw [sub_mul, one_mul, one_div_mul_eq_div] at h
        linarith
    · simpa only [budget, ite_eq_right hg] using positive_upper D hp (lt_of_le_of_ne hp.2.2.1 (Ne.symm hg))
  · rintro p ⟨hp, _, ⟨D⟩⟩
    refine ⟨stepSize p, ?_, rfl⟩
    by_cases hg : p.γ = 0
    · simp [stepSize, hg]
    · have hgp := lt_of_le_of_ne hp.2.2.1 (Ne.symm hg)
      have hR := (LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hgp).1
      unfold stepSize
      rw [ite_eq_right hg]
      split
      · positivity
      · exact LongTails.Proofs.SeparableLogisticUpperExecution.rate_pos D hp.1 hgp

end OracleTemplate.EmpiricalLogisticExcessGD
