import LongTails.Setups.CorruptedSharpConvex
import LongTails.Proofs.CorruptedSharpRate

open OracleTemplate MeasureTheory
open LongTails.Setups.CorruptedSharpConvex LongTails.Algorithms.CorruptedSharpRestart
open LongTails.Proofs.CorruptedSharpTranscript LongTails.Proofs.CorruptedSharpRate

namespace LongTails.Theorems.CorruptedSharpRestart

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := p.L / p.μ
  ⌈2^19 * (κ^2 * (1 + Real.log (1 + p.μ*p.D/p.ε)) + κ*p.k)⌉₊

theorem result : Convergence LongTails.Setups.CorruptedSharpConvex.spec budget := by
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  intro p hp f O hO
  obtain ⟨hc,hl,⟨z,hz,hzD⟩,hs,hfault⟩ := hO
  let Ω := (algorithm p).Seed × ((t : ℕ) → O.Seed t)
  let P : ProbabilityMeasure Ω :=
    ⟨((algorithm p).law : Measure (algorithm p).Seed).prod (O.law : Measure _), inferInstance⟩
  change ∃ z, IsMinOn f Set.univ z ∧ ∃ risk : Ω → ℝ, Integrable risk (P : Measure Ω) ∧
    (∀ᵐ ω ∂(P : Measure Ω), f (execute O (algorithm p) (budget p) ω.1 ω.2) - f z ≤ risk ω) ∧
    (∫ ω, risk ω ∂(P : Measure Ω)) ≤ p.ε
  refine ⟨z,hz,(fun _ => p.ε),integrable_const _,Filter.Eventually.of_forall ?_,by simp⟩
  rintro ⟨⟨⟩,ξ⟩
  obtain ⟨hr,n,e,ht,hn,he⟩ := drive_path O ξ f (plan p) [] .nil
  have hb := hfault _ hr
  simp only [faults, List.filter_nil, List.length_nil, zero_add] at he
  obtain ⟨hcount,hacc⟩ := plan_bound p hp f hc hl hs hz hzD ht (he ▸ hb)
  have hK := call_count p hp
  have hrun := execute_plan p O ξ (budget p 0) (by simpa [hn,hcount,budget] using hK)
  change f (execute O (algorithm p) (fun _ => budget p 0) () ξ) - f z ≤ p.ε
  rw [hrun]
  exact hacc

end LongTails.Theorems.CorruptedSharpRestart
