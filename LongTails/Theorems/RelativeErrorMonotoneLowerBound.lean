import LongTails.TemplateLowerBound
import LongTails.Setups.RelativeErrorMonotone
import LongTails.Proofs.RelativeMonotoneInstance

namespace LongTails.Theorems.RelativeErrorMonotoneLowerBound

open OracleTemplate MeasureTheory LongTails.Proofs.RelativeMonotone
open scoped Real

noncomputable def budget : (let S := LongTails.Setups.RelativeErrorMonotone.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := Real.sqrt (1 - p.α ^ 2)
  ⌊(c * p.L * p.R / (64 * p.ε)) ^ p.γ⌋₊

theorem result : NonConvergence LongTails.Setups.RelativeErrorMonotone.spec budget := by
  intro p hp A _ b hb
  obtain ⟨n, M, d, hm, hd, ha, hR, hr, hM⟩ := parameters p hp (N := budget p 0) (by
    unfold budget
    rw [hp.2.2.2.2.2.2.2])
  have : NeZero M := ⟨hm.ne'⟩
  let J : Slots (EuclideanSpace ℂ (Fin n)) (budget p 0) M
      →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p.d) :=
    inclusion (by rw [finrank_euclideanSpace_fin]; exact hd)
  let a := d.c * p.L / 4
  have hL := hp.1
  have hc := d.hc
  have hε := hp.2.2.2.2.1
  let P := (A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ()))
  obtain ⟨s, hs⟩ := d.hard J a A (b 0) (hb 0) hε (by unfold a; positivity) hr hM P
  have he : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [he]
  exact ⟨fun x => a • d.field J s x, d.actual J a s, d.valid_instance p J s hL ha hR, hs⟩

end LongTails.Theorems.RelativeErrorMonotoneLowerBound
