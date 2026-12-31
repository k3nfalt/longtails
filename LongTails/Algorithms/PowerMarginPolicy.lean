import LongTails.Algorithms.PowerMarginCutPlan
import LongTails.Algorithms.PowerMarginEscalation
import LongTails.Algorithms.PowerMarginDescent

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex LongTails.Algorithms.PowerMarginPhases

namespace LongTails.Algorithms.PowerMarginTuning

noncomputable def fraction (p : Params) := min 1 (min p.ρ p.z₀ / (2*p.G))

noncomputable def response (p : Params) :=
  min (min (1/64) (p.κ/16)) (min (p.κ/(8*p.K)) ((p.κ/(16*p.K))^(1/(p.β-1))/8))

noncomputable def width (d : ℕ) (a s D : ℝ) := ⌈65536 + log (d/(a*s*D))⌉₊

noncomputable def mesh (L : ℕ) := ⌈exp (100*L)⌉₊

noncomputable def stages (D : ℝ) := ⌈log (1/(2*D)) / log 2⌉₊

noncomputable def steps (s a : ℝ) := ⌈2/(s*a^24)⌉₊

noncomputable def count (d L : ℕ) (a D : ℝ) := ⌈(L:ℝ)^14*d/(a^94*D^4)⌉₊

noncomputable def block (d L : ℕ) (a D : ℝ) := ⌈(L:ℝ)^2*(d+1/(a^86*D^4))⌉₊

noncomputable def schedule (d L : ℕ) (κ β a D Δ : ℝ) : Design :=
  let A := 128*√d*L
  let R := count d L a D
  let B := block d L a D
  let j := 8192*L
  { L, K := ⌈A*(mesh L:ℝ)^2*√d⌉₊, σ := 1/A, τ := 1/(A*L^3),
    a, κ, β, Δ, tests := R*B, group := B, size := R*B, rounds := R,
    cuts := j, pilots := j, repeats := j }

noncomputable def scheme (p : Params) (s a D : ℝ) (L : ℕ) : Trial (Pair p.d) (Ball p.d) :=
  phases s (schedule p.d L p.κ p.β a D) (8192*L) (steps s a) (retract 0) (stages D)

noncomputable def chordPlan (p : Params) : Trial (Pair p.d) (Ball p.d) :=
  let s := fraction p
  let a := response p
  let D := s*p.ε/8
  scheme p s a D (width p.d a s D)

end LongTails.Algorithms.PowerMarginTuning

end

section

open OracleTemplate LongTails.Setups.PowerMarginConvex LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginTuning
open LongTails.Algorithms.PowerMarginParameters
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Algorithms.PowerMarginPolicy

noncomputable def rankCost (p : Params) :=
  let u := tune p
  1048576*u.J*((u.M+1)*4^u.M)*((u.M+1)*u.N + u.n)

noncomputable def chordCost (p : Params) :=
  let s := fraction p
  let a := response p
  let D := s*p.ε/8
  let L := width p.d a s D
  stages D*(steps s a*(11*(8192*L)^2*(count p.d L a D * block p.d L a D)))

noncomputable def broad (p : Params) : Trial (Pair p.d) (Ball p.d) :=
  if p.ε < p.G ∧ 1 < p.β ∧ chordCost p ≤ rankCost p then chordPlan p else plan p

noncomputable def choose (p : Params) : Trial (Pair p.d) (Ball p.d) :=
  if p.ε < p.G ∧ PowerMarginCuts.cutCost p ≤
      (if 1 < p.β then min (rankCost p) (chordCost p) else rankCost p) then
    PowerMarginCuts.cutPlan p
  else broad p

noncomputable def optimize (p : Params) : Algorithm (Pair p.d) Bool (Ball p.d) :=
  (choose p).algorithm (retract 0,retract 0) (retract 0)

end LongTails.Algorithms.PowerMarginPolicy

end
