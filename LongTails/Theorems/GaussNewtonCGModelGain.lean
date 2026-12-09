import LongTails.Template
import LongTails.Setups.GaussNewtonInnerModelGain
import LongTails.Proofs.GaussNewton.InnerExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonCGModelGain

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonInnerModelGain.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  1 + ⌈0.63*Real.sqrt p.κ⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonInnerModelGain.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.GaussNewtonConjugateGradient.method (Vec p.n),
    ?_, fun _ _ ↦ trivial⟩
  intro p ⟨hM,_⟩ I O ⟨hf,hκ,hz,ho⟩
  apply Filter.Eventually.of_forall
  rintro ⟨seed,ξ⟩
  let j := ⌈0.63*Real.sqrt p.κ⌉₊
  have hb : budget p = fun _ ↦ j+1 := funext fun _ ↦ Nat.add_comm 1 j
  dsimp only
  rw [hb,GaussNewtonJMLR.CG.model_execution I p.M O ho j seed ξ]
  obtain ⟨hmin,hgain,_⟩ := GaussNewtonJMLR.CG.iteration_budgets I.r I.J hM hf j
  change GaussNewtonJMLR.CG.condition I.r I.J p.M = p.κ at hκ
  rw [hκ] at hgain
  have bound := hgain (Nat.le_ceil _)
  let w := LongTails.Proofs.GaussNewtonWoodbury.step I.J (mul_pos hM hf) I.r
  let Q := LongTails.GaussNewtonInner.objective I p.M
  have hzw : Q I.z ≤ Q w := hz (Set.mem_univ _)
  have hwz : Q w ≤ Q I.z := hmin (Set.mem_univ _)
  have eq : LongTails.GaussNewtonInner.objective I p.M I.z = Q w := le_antisymm hzw hwz
  rw [eq]
  exact bound

end LongTails.Theorems.GaussNewtonCGModelGain
