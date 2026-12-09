import LongTails.Setups.LogisticTargetCubic
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetCubic

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetCubic.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1 / Real.sqrt p.ε
  ⌈2144*κ*H⌉₊

theorem result : Convergence LongTails.Setups.LogisticTargetCubic.spec budget := by
  apply upper (row := .cubic) (fun p => budget p (0 : Fin 1))
  intro p hp I
  exact high_hit I hp.1.1.1 hp.1.2 hp.1.1.2.1 hp.2.2.2.1.le

end OracleTemplate.LogisticTargetCubic
