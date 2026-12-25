import LongTails.Setups.EnvelopeSaddle
import LongTails.Proofs.SaddleDecisionTree

namespace LongTails.Theorems.AdaptiveEnvelopeSaddleLowerBound

open OracleTemplate LongTails.Setups.EnvelopeSaddle LongTails.Proofs

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  1 + ⌊max ((p.B : ℝ) / 2 ^ 330) ((Nat.size p.K : ℝ) / 16)⌋₊

theorem result : NonConvergence LongTails.Setups.EnvelopeSaddle.spec budget := by
  rintro p ⟨hp, hB, hd, hdim⟩ A _ b hb
  have he : b = fun _ => b 0 := funext (fun i => congrArg b (Subsingleton.elim i 0))
  obtain ⟨f, hf, hn⟩ := SaddleDecisionTree.combined hp hB hd hdim A (b 0) (hb 0)
  refine ⟨f, SaddleSimulation.exactOracle (SaddleCalibration.base p) f, hf, ?_⟩
  rw [he]
  exact hn

end LongTails.Theorems.AdaptiveEnvelopeSaddleLowerBound
