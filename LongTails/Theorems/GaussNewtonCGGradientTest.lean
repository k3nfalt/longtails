import LongTails.Template
import LongTails.Setups.GaussNewtonInnerGradientTest
import LongTails.Proofs.GaussNewton.InnerExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonCGGradientTest

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonInnerGradientTest.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  1 + ⌈Real.sqrt p.κ/4*Real.log (8*p.κ+4)⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonInnerGradientTest.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.GaussNewtonConjugateGradient.method (Vec p.n),
    ?_, fun _ _ ↦ trivial⟩
  intro p ⟨hM,_⟩ I O ⟨hf,hκ,hz,ho⟩
  apply Filter.Eventually.of_forall
  rintro ⟨seed,ξ⟩
  let j := ⌈Real.sqrt p.κ/4*Real.log (8*p.κ+4)⌉₊
  have hb : budget p = fun _ ↦ j+1 := funext fun _ ↦ Nat.add_comm 1 j
  dsimp only
  rw [hb,GaussNewtonJMLR.CG.model_execution I p.M O ho j seed ξ]
  obtain ⟨_,_,htest⟩ := GaussNewtonJMLR.CG.iteration_budgets I.r I.J hM hf j
  change GaussNewtonJMLR.CG.condition I.r I.J p.M = p.κ at hκ
  rw [hκ] at htest
  exact htest (Nat.le_ceil _)

end LongTails.Theorems.GaussNewtonCGGradientTest
