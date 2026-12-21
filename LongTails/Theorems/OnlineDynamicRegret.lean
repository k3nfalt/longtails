import LongTails.Setups.OnlineDynamicRegret
import LongTails.Proofs.OnlineDynamicRegret

namespace OracleTemplate.OnlineDynamicRegret

open LongTails.Setups.OnlineDynamicRegret

noncomputable def bound (p : Params) (T : Horizon) : ℝ :=
  p.G * Real.sqrt (p.D * (p.D + 2 * p.V) * T)

theorem result : OnlineConvergence LongTails.Setups.OnlineDynamicRegret.spec bound := by
  refine ⟨algorithm, ?_, fun _ _ _ => trivial⟩
  intro p T hp losses O ho
  dsimp only
  have h := execution_success (spec.publicInput p T) hp losses O ho
  intro seed
  exact h seed.1 seed.2

end OracleTemplate.OnlineDynamicRegret
