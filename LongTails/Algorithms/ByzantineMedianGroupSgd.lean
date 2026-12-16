import LongTails.Setups.ByzantineDistributedConvex
import LongTails.Algorithms.AdaptiveEntropic
import LongTails.Algorithms.Clipping
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory

namespace LongTails.Algorithms.ByzantineMedianGroupSgd

open DistributedTemplate
open LongTails.Setups.ByzantineDistributedConvex

structure Config (p : Params) where
  iterations : ℕ+
  η : ℝ

noncomputable def iterations (p : Params) : ℕ+ :=
  ⟨max 1 ⌈64 * p.L * p.R ^ 2 / p.ε⌉₊, by omega⟩

noncomputable def config (p : Params) : Config p where
  iterations := iterations p
  η := 1 / (16 * p.L)

noncomputable def timeBudget (p : Params) (c : Config p) : Time :=
  (c.iterations : ℕ) * roundTime p

noncomputable def projectBallE (p : Params) (center : Point p) (radius : ℝ) (x : Point p) :
    Point p :=
  center + OracleTemplate.clip radius (x - center)

noncomputable def proj (p : Params) (x : Point p) : Point p :=
  projectBallE p p.x0 p.R x

noncomputable def estimate (p : Params) (values : RoundReply p) : Point p :=
  OracleTemplate.AdaptiveHeavyTailSimplex.medianCenter (List.ofFn values)

structure State (p : Params) where
  point : Point p
  selected : Point p
  outputIndex : ℕ
  iteration : ℕ := 0
  pending : Bool := false
  wakeAt : Time := 0

noncomputable def advanceStep (p : Params) (c : Config p) (s : State p) (values : RoundReply p) :
    State p :=
  let point := proj p (s.point - c.η • estimate p values)
  { s with
    point := point
    selected := if s.iteration + 1 = s.outputIndex then point else s.selected
    iteration := s.iteration + 1
    pending := false }

noncomputable def trajectory (p : Params) (c : Config p)
    (g : Fin p.n → Point p → p.Ω → Point p) (samples : Samples p) : ℕ → Point p
  | 0 => p.x0
  | k + 1 =>
      let x := trajectory p c g samples k
      proj p (x - c.η • estimate p (roundMeans p g x (samples k)))

noncomputable def output (p : Params) (c : Config p)
    (g : Fin p.n → Point p → p.Ω → Point p)
    (seed : Fin c.iterations × Samples p) : Point p :=
  trajectory p c g seed.2 seed.1.val

noncomputable def algorithm (p : Params) (c : Config p) :
    Algorithm (ComputeQuery p) (ComputeReply p) (CommReply p) (Point p) 1 where
  clock _ := 0
  timer _ := timeBudget p c + 1
  Seed := Fin c.iterations
  law := ⟨(PMF.uniformOfFintype (Fin c.iterations)).toMeasure, inferInstance⟩
  State := State p
  root := 0
  initial _ seed := { point := p.x0, selected := p.x0, outputIndex := seed.val }
  update _ s _ notification :=
    match notification with
    | .computed values => advanceStep p c s values
    | _ => s
  query _ s _ :=
    let idle := (.advance 0, { s with wakeAt := timeBudget p c + 1 })
    if s.pending then idle
    else if s.iteration < c.iterations then
      (.compute ⟨s.point, s.iteration⟩, { s with pending := true, wakeAt := timeBudget p c + 1 })
    else idle
  output s := s.selected

end LongTails.Algorithms.ByzantineMedianGroupSgd
