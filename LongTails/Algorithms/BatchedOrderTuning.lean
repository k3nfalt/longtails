import LongTails.Algorithms.BatchedOrderSearch
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open LongTails.Setups.BatchedOrderConvex
open scoped Classical

namespace LongTails.Algorithms.BatchedOrderTuning

noncomputable def axisCase (p : Params) : Prop :=
  2^27*Real.sqrt p.d*p.G*p.R ≤ p.ε*(p.B : ℝ)^(1-(p.r : ℝ))

noncomputable def distortion (p : Params) : ℝ := if axisCase p then Real.sqrt p.d else 2

noncomputable def directions (p : Params) : ℕ := if axisCase p then 2*p.d else 2*5^p.d

noncomputable def levels (x : ℝ) := ⌈Real.log x / Real.log 2⌉₊

noncomputable def meshDepth (p : Params) := levels (16*p.L*p.R/p.ε)

noncomputable def precision (p : Params) := levels (2048*distortion p*p.L*p.R/p.ε)

noncomputable def stages (p : Params) := (p.d+1)*(3*p.d*meshDepth p+1)

noncomputable def decisions (p : Params) :=
  stages p*(stages p+1+directions p*(directions p+precision p))

noncomputable def tolerance (p : Params) : ℝ := p.ε/(32768*distortion p*p.R)

noncomputable def radius (p : Params) : ℝ := p.ε/(64*p.L)

noncomputable def risk (p : Params) : ℝ := p.δ/(2*decisions p)

noncomputable def gridSize (p : Params) := ⌈(p.d : ℝ)^2*p.L/(tolerance p*risk p)⌉₊+1

noncomputable def spacing (p : Params) : ℝ := radius p/((p.d+1 : ℝ)*(gridSize p+2 : ℝ))

noncomputable def scale (p : Params) : ℝ := max 1 (2^27*distortion p*p.G*p.R/p.ε)

noncomputable def exponent (p : Params) : ℝ := max 2 (1-(p.r : ℝ))⁻¹

noncomputable def batchSize (p : Params) := min p.B ⌈scale p ^ exponent p⌉₊

noncomputable def repeats (p : Params) := ⌈2048 * max 1 (p.G^2/(batchSize p * tolerance p^2)) *
  Real.log (2*decisions p/p.δ)⌉₊

end LongTails.Algorithms.BatchedOrderTuning
