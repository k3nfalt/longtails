import LongTails.Template
import LongTails.Setups.FunctionalConstraintConvex
import Mathlib.Analysis.InnerProductSpace.Basic

namespace OracleTemplate.FunctionalConstraintConvex

open LongTails.Setups.FunctionalConstraintConvex

noncomputable def penaltyCoefficient (p : Params) : ℝ := 2 / p.ε

noncomputable def penaltySmoothness (p : Params) : ℝ :=
  p.L + penaltyCoefficient p * (1 + p.L)

noncomputable def stepSize (p : Params) : ℝ := 1 / penaltySmoothness p

noncomputable def penaltyGradient (p : Params) (r : p.E × p.E × ℝ) : p.E :=
  r.1 + (penaltyCoefficient p * max r.2.2 0) • r.2.1

noncomputable def algorithm (p : Params) :
    Algorithm p.E (p.E × p.E × ℝ) p.E 1 where
  State := p.E
  initial _ := p.x0
  query x := (0, x)
  update x r := x - stepSize p • penaltyGradient p r
  output x := x

end OracleTemplate.FunctionalConstraintConvex
