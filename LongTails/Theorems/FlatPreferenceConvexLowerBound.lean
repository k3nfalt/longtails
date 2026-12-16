import LongTails.TemplateLowerBound
import LongTails.Setups.FlatPreferenceConvexHard
import LongTails.Proofs.PreferenceInformationLower

open OracleTemplate
open LongTails.Setups.FlatPreferenceConvexHard (spec)
open LongTails.Proofs.PreferenceLinearFamily (loss chance admissible)
open LongTails.Proofs.PreferenceInformationLower (exists_failure budget_energy)
open LongTails.Proofs.DuelingTestingExecution (oracle)

namespace LongTails.Theorems.FlatPreferenceConvexLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → NatWithMinusOne) := fun p _ =>
  let q := p.k + 1
  ⌊(p.d / (96 * (q : ℝ) * p.ε ^ 2)) ^ q * Real.log (1 / p.δ) / (32 * p.c ^ 2)⌋₊

theorem result : NonConvergence LongTails.Setups.FlatPreferenceConvexHard.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.cast_le, Nat.cast_add, Nat.cast_one] at hb
  obtain ⟨θ, hfail⟩ := exists_failure hp A (b 0) (budget_energy hp (hb 0))
  refine ⟨loss p θ, oracle (chance p θ), admissible hp θ, ?_⟩
  have heq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [heq]
  exact hfail

end LongTails.Theorems.FlatPreferenceConvexLowerBound
