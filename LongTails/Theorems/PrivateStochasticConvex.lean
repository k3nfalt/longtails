import LongTails.Proofs.PrivateStochasticConvex
import LongTails.Setups.PrivateStochasticConvex

open OracleTemplate

namespace LongTails.Theorems.PrivateStochasticConvex

open LongTails.Setups.PrivateStochasticConvex
open OracleTemplate.PrivateStochasticConvex

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun _ _ => 1

theorem result : PrivateConvergence spec budget :=
  privateConvergence budget (fun _ _ => rfl)

end LongTails.Theorems.PrivateStochasticConvex
