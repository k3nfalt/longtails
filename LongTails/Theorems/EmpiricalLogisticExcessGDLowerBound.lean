import LongTails.Setups.EmpiricalLogisticExcessGDLower
import LongTails.Proofs.EmpiricalLogisticPositive

open MeasureTheory
open LongTails.Setups.EmpiricalLogisticExcessGDLower (Params nearby challenge dataset)
open LongTails.Setups.EmpiricalLogisticExcessGD
open LongTails.Proofs.EmpiricalLogisticExcess
open LongTails.Proofs.SeparableLogisticLowerExecution (exactOracle)
open LongTails.Proofs.SeparableLogisticExecution (stoppedStep execute_stopped)

namespace OracleTemplate.EmpiricalLogisticExcessGDLowerBound

noncomputable def budget : (let S := LongTails.Setups.EmpiricalLogisticExcessGDLower.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  if p.γ = 0 then p.calls else
    let c := (p.R / p.γ)^2
    let H := 1 / Real.sqrt p.ε
    let M := Real.log (2 / p.ε) / p.ε
    let Δ := Real.log 2 - p.ε
    if (p.n : ℝ) < H then ⌊c * H / 2^18000⌋₊ else ⌊c * Δ * min (p.n : ℝ) M / 2^35⌋₊

theorem result : NonConvergence LongTails.Setups.EmpiricalLogisticExcessGDLower.spec
    budget := by
  rintro p ⟨hp, hf, ⟨P⟩⟩ A ⟨η, hη, rfl⟩ b hb
  change Params at p
  change Fin 1 → ℕ at b
  have hard : ∃ D : LongTails.Setups.SeparableLogisticLossGD.Instance p.toParams,
      nearby p D ∧ p.ε < excess D.val ((stoppedStep D.val η)^[b 0] 0) := by
    cases hw : p.window with
    | none =>
      have hh : 0 < p.γ ∨ belowThreshold p.toParams := by simpa [challenge, hw] using hf
      have hnear (D) : nearby p D := by simp [nearby, hw]
      rcases hh with hg | hz
      · obtain ⟨D, hD⟩ := positive_lower P hp hg η hη (b 0)
          (by simpa only [budget, ite_eq_right hg.ne'] using hb (0 : Fin 1))
        exact ⟨D, hnear D, hD⟩
      · obtain ⟨D, hD⟩ := endpoint_hard hp hz η p.calls
        exact ⟨D, hnear D, hD _ (by simpa only [budget, hz.1, ite_true] using hb (0 : Fin 1))⟩
    | some v =>
      obtain ⟨z, r⟩ := v
      simp only [challenge, hw] at hf
      obtain ⟨hg, hR, hr, hRz, hmz, hε⟩ := hf
      obtain ⟨y, hy, hRy, hmy, fail⟩ := local_failure z
        (by rwa [← radius_eq_norm, hRz]) hmz hε η p.calls (Metric.ball_mem_nhds z hr)
      let D : LongTails.Setups.SeparableLogisticLossGD.Instance p.toParams :=
        ⟨dataset y, hmy.trans hg.symm, hRy.trans hRz⟩
      refine ⟨D, ?_, fail _ (by simpa only [budget, hg, ite_true] using hb (0 : Fin 1))⟩
      have hs : LongTails.Setups.SeparableLogisticLossGD.signed (dataset y) = y :=
        funext (signed_dataset y)
      simpa [nearby, hw, D, Metric.mem_ball, hs] using hy
  obtain ⟨D, hn, hD⟩ := hard
  refine ⟨D, exactOracle D, ⟨fun _ _ _ => rfl, hn⟩, ?_⟩
  change ¬ (∀ᵐ ω ∂((LongTails.Setups.SeparableLogisticLossGD.gd p.toParams η).law : Measure _).prod
    ((exactOracle D).law : Measure _), excess D.val (execute (exactOracle D)
      (LongTails.Setups.SeparableLogisticLossGD.gd p.toParams η) b ω.1 ω.2) ≤ p.ε)
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  change excess D.val (execute (exactOracle D) (LongTails.Setups.SeparableLogisticLossGD.gd
    p.toParams η) b ω.1 ω.2) ≤ p.ε at hω
  have he : b = fun _ => b 0 := funext fun i => by fin_cases i; rfl
  rw [he, execute_stopped p.toParams D η (exactOracle D) (fun _ _ _ => rfl) (b 0) ω.1 ω.2] at hω
  exact hD.not_ge hω

end OracleTemplate.EmpiricalLogisticExcessGDLowerBound
