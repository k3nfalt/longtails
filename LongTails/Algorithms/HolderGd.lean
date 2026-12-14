import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LongTails.Algorithms.HolderGd

open OracleTemplate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def stepSize (H ν ε : ℝ) : ℝ := (ε ^ (1 - ν) / (2 * H)) ^ (1 / ν)

noncomputable def gdStep (H ν ε : ℝ) (x g : E) : E :=
  if ‖g‖ ≤ ε then x else x - stepSize H ν ε • g

noncomputable def holderGd (H ν ε : ℝ) (x0 : E) : Algorithm E (ℝ × E) E where
  State := E
  initial _ := x0
  query x := (0, x)
  update x r := gdStep H ν ε x r.2
  output x := x

end LongTails.Algorithms.HolderGd
