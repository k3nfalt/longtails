import LongTails.Setups.StrongGrowthGeneralizedConvex
import LongTails.Algorithms.Batched
import LongTails.Algorithms.MultiplicativeRobustEstimator
import Mathlib.Analysis.SpecialFunctions.Exp

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

noncomputable def slope (p : Params) : ℝ := max p.L1 p.R⁻¹

noncomputable def scale (p : Params) : ℝ := Real.sqrt (1 + slope p * p.R)

noncomputable def confidence (p : Params) : ℝ := 256 * (1 + Real.log (4 / p.δ))

noncomputable def horizon (p : Params) : ℕ :=
  ⌈2^60 * confidence p *
    (2 + p.L1 * p.R + Real.sqrt (p.L0 * p.R^2 / p.ε))⌉₊

noncomputable def groups (p : Params) : ℕ :=
  ⌈2 * Real.log (8 * (horizon p + 1 : ℝ) / p.δ)⌉₊

noncomputable def batch (p : Params) : ℕ := ⌈2^20 * p.ρ⌉₊ + 1

noncomputable def threshold (p : Params) : ℝ :=
  4 * p.L0 * Real.exp (16 * scale p) / slope p

noncomputable def initialWeight (p : Params) : ℝ :=
  1 / (64 * p.L0 * Real.exp (16 * scale p))

noncomputable def project (p : Params) (x : Space p) : Space p :=
  p.x0 + clip p.R (x - p.x0)

abbrev State (p : Params) := Bool × ℝ × Space p × Space p

noncomputable def warmState (p : Params) (active : Bool) (x : Space p) : State p :=
  (active, initialWeight p, x, x)

noncomputable def warm (p : Params) (s : State p) (pilot raw : Space p) : State p :=
  if !s.1 || ‖pilot‖ ≤ threshold p then warmState p false s.2.2.1
  else warmState p true (project p
    (s.2.2.1 - (p.R / (scale p * ‖pilot‖)) • raw))

noncomputable def ratio (p : Params) (A : ℝ) : ℝ :=
  1 / (4 * scale p + 128 * Real.sqrt (confidence p * p.L0 * A))

noncomputable def increment (p : Params) (A : ℝ) (pilot : Space p) : ℝ :=
  let r := ratio p A
  A * r / (1 + 8192 * confidence p * A * r *
    (r * (p.L0 + 2 * slope p * ‖pilot‖) + ‖pilot‖ / p.R))

noncomputable def predictor (p : Params) (s : State p) : Space p :=
  let r := ratio p s.2.1
  (1 - r) • s.2.2.1 + r • s.2.2.2

noncomputable def cold (p : Params) (s : State p) (pilot raw : Space p) : State p :=
  let A := s.2.1
  if 16 * p.R^2 / p.ε ≤ A then s else
    let r := ratio p A
    let a := increment p A pilot
    let t := a / ((A + a) * r)
    let z := predictor p s - (128 * confidence p * a * r) • pilot
    let m := clip (p.R / (confidence p * a)) raw
    (false, A + a, (1 - t) • s.2.2.1 + t • z, project p (s.2.2.2 - a • m))

noncomputable def blockAlgorithm (p : Params) :
    Algorithm (Space p) (Space p × Space p) (Space p) where
  State := ℕ × State p
  initial _ := (0, warmState p true p.x0)
  query s := (0, if s.1 < horizon p then s.2.2.2.1 else predictor p s.2)
  update s reply := (s.1 + 1, if s.1 < horizon p then warm p s.2 reply.1 reply.2
    else cold p s.2 reply.1 reply.2)
  output s := s.2.2.2.1

noncomputable def decode (p : Params)
    (v : Fin ((groups p + 2) * batch p) → Space p) : Space p × Space p :=
  let m := fun i : Fin (groups p + 2) =>
    (1 / (batch p : ℝ)) • ∑ j : Fin (batch p), v (finProdFinEquiv (i, j))
  (MultiplicativeRobustEstimator.medoid (fun i => m i.succ), m 0)

noncomputable def algorithm (p : Params) : Algorithm (Space p) (Space p) (Space p) :=
  batched (n := (groups p + 2) * batch p) (by unfold batch; positivity)
    (blockAlgorithm p) (fun s _ => ((blockAlgorithm p).query s).2)
    (fun _ => decode p) 0

noncomputable def output (p : Params) (O : Oracle (Space p) (Space p)) (n : ℕ)
    (ξ : ∀ k, O.Seed k) : Space p :=
  execute O (algorithm p) (fun _ => n) () ξ

end OracleTemplate.StrongGrowthSplit
