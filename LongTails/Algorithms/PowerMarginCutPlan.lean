import LongTails.Algorithms.PowerMarginCuts

open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Ball)
open LongTails.Algorithms.PowerMarginChampion LongTails.Algorithms.PowerMarginSearch
open LongTails.Algorithms.PowerMarginStep (Pair)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open Real

noncomputable section

namespace LongTails.Algorithms.PowerMarginCuts

def rounds (d : ℕ) (a G : ℝ) := ⌈64*d^2*log (2*G/a)⌉₊

def passes (a G s : ℝ) := ⌈2*log (2*G/a)/s⌉₊

def trials (d : ℕ) := ⌈2^23*(d:ℝ)^4*log (4*d)⌉₊

def cap (d : ℕ) (a G : ℝ) := rounds d a G * ((trials d + 1)*(2*d))

def threshold (d : ℕ) (s a : ℝ) := s*a/(2^30*d^6)

def tune (d : ℕ) (a G s κ β : ℝ) : Plan :=
  let e := threshold d s a
  { α := 1/(32*d^2), h := 1/(1024*d^2), r := s/(512*d), κ, β, e,
    n := ⌈128*log (8*G*cap d a G/(s*a))/(κ*e^β)^2⌉₊, M := trials d }

def gather (d : ℕ) (a G s : ℝ) (q : Plan) : Trial (Pair d) (Ball d) :=
  repeatStep (sweep (contest s (q.κ*q.e^q.β/4) q.n)
    (centers q (rounds d a G) (Ball d))) (retract 0) (passes a G s)

def cutCost (p : Params) :=
  let a := p.ε / 16
  let s := min 1 (p.ρ/(2*p.G))
  let q := tune p.d a p.G s p.κ p.β
  passes a p.G s * (cap p.d a p.G + rounds p.d a p.G)*q.n

def cutPlan (p : Params) :=
  let a := p.ε / 16
  let s := min 1 (p.ρ/(2*p.G))
  gather p.d a p.G s (tune p.d a p.G s p.κ p.β)

end LongTails.Algorithms.PowerMarginCuts

end
