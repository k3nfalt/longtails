import LongTails.Algorithms.OnlineGradientDescent
import LongTails.Setups.OnlineDynamicRegret
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OracleTemplate.OnlineDynamicRegret

open LongTails.Setups.OnlineDynamicRegret

noncomputable def stepSize (p : Public) : ℝ :=
  Real.sqrt (p.D * (p.D + 2 * p.V)) / (p.G * Real.sqrt p.T)

noncomputable def project (p : Public) (z : EuclideanSpace ℝ (Fin p.d)) : p.K :=
  OnlineGradientDescent.project
    { d := p.d, K := p.K, x0 := p.x0, D := p.D, G := p.G, T := p.T } z

noncomputable def trajectory (p : Public) (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ) : ℕ → p.K
  | 0 => p.x0
  | t + 1 => project p ((trajectory p losses t).val - stepSize p • gradient (losses t) (trajectory p losses t))

noncomputable def algorithm (p : Public) : Algorithm p.K (EuclideanSpace ℝ (Fin p.d)) Unit where
  State := p.K
  initial _ := p.x0
  query x := (0, x)
  update x g := project p (x.val - stepSize p • g)
  output _ := ()

end OracleTemplate.OnlineDynamicRegret
