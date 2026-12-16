import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.Basic

namespace OracleTemplate.CompressedSgd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def compressedSgd (decode : E → Bool → E) (η : ℝ) (x0 : E) :
    Algorithm E Bool E where
  State := ℕ × E × E
  initial _ := (0, x0, 0)
  query state := (0, state.2.1)
  update state reply :=
    (state.1 + 1, state.2.1 - η • decode state.2.1 reply, state.2.2 + state.2.1)
  output state := if state.1 = 0 then x0 else (state.1 : ℝ)⁻¹ • state.2.2

end OracleTemplate.CompressedSgd
