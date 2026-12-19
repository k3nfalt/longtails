import LongTails.Setups.OnlineLongTermConstraint
import LongTails.Proofs.OnlineLongTermConstraint

namespace OracleTemplate.OnlineLongTermConstraint

open LongTails.Setups.OnlineLongTermConstraint

noncomputable def bound (p : Params) (T : Horizon) : ℝ :=
  (p.D * p.G + p.D * p.H) * T

theorem result : OnlineConvergence LongTails.Setups.OnlineLongTermConstraint.spec bound := by
  refine ⟨algorithm, ?_, fun _ _ _ => trivial⟩
  intro p T hp I O ho
  dsimp only
  have h := execution_success (spec.publicInput p T) hp I O ho
  intro seed
  exact h seed.1 seed.2

end OracleTemplate.OnlineLongTermConstraint
