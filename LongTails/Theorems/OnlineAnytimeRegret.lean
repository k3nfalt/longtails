import LongTails.Setups.OnlineAnytimeRegret
import LongTails.Proofs.OnlineAnytimeRegret

namespace OracleTemplate.OnlineAnytimeRegret

open LongTails.Setups.OnlineAnytimeRegret

noncomputable def bound (p : Params) (T : Horizon) : ℝ := 2 * p.D * p.G * Real.sqrt T

theorem result : OnlineConvergence LongTails.Setups.OnlineAnytimeRegret.spec bound := by
  refine ⟨algorithm, ?_, fun _ _ _ => trivial⟩
  intro p T hp losses O ho
  dsimp only
  have h := execution_success (spec.publicInput p T) T hp losses O ho
  intro seed
  exact h seed.1 seed.2

end OracleTemplate.OnlineAnytimeRegret
