import LongTails.Setups.PowerMarginConvex
import LongTails.Algorithms.PowerMarginPolicy
import LongTails.Proofs.PowerMarginOutput
import LongTails.Proofs.PowerMarginRankBound

open Real OracleTemplate
open LongTails.Setups.PowerMarginConvex (spec)
open LongTails.Algorithms.PowerMarginPolicy
open LongTails.Proofs.PowerMarginChordBound (compact_cost)
open LongTails.Proofs.PowerMarginOutput (successful)

namespace LongTails.Theorems.PowerMarginConvexUpperBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let a := p.ε / 16
  let L := ⌈256 + log ((p.d:ℝ)*p.G/a)⌉₊
  let Q := 512*p.G*√p.d*L^2/a
  let r := min 1 (p.ρ/(2*p.G))
  let h := min a p.ρ/(32*√p.d)
  let s := p.κ * min (h^p.β) (Q*(h/Q)^p.β)
  let t := p.κ * (r*a)^p.β
  let U := ⌈2^40*log (2*p.G/a)*Q^2*log Q/r*(4*(log Q)^2/s^2 + log (Q/r)/t^2)⌉₊
  let C := 2^33*(p.d:ℝ)^7*log (4*p.d)*log (2*p.G/a)
  let v := p.κ*(r*a/(2^30*p.d^6))^p.β
  let V := ⌈2048*C*log (2*p.G/a)*log (8*p.G*C/(r*a))/(r*v^2)⌉₊
  let α := min 1 (min p.ρ p.z₀/(2*p.G))
  let c := min (min (1/64) (p.κ/16)) (min (p.κ/(8*p.K)) ((p.κ/(16*p.K))^(1/(p.β-1))/8))
  let D := α*p.ε/8
  let H := ⌈65536 + log (p.d/(c*α*D))⌉₊
  let W := ⌈2^35*log (1/D)*(H:ℝ)^18*p.d*(p.d+1/(c^86*D^4))/(α*c^118*D^4)⌉₊
  if (p.G:ℝ) ≤ p.ε then 0 else if 1 < p.β then min V (min U W) else min V U

theorem result : Convergence LongTails.Setups.PowerMarginConvex.spec budget := by
  refine ⟨optimize,?_,fun _ _ => trivial⟩
  intro p hp f O hO
  apply successful p hp.1 f O hO (budget p 0)
  unfold budget
  by_cases h : (p.G:ℝ) ≤ p.ε
  · simp only [ite_eq_left h,le_refl]
  rw [ite_eq_right h,ite_eq_right h]
  have hv := LongTails.Proofs.PowerMarginCutRate.cut_compact hp.1 hp.2 (lt_of_not_ge h)
  have hr := LongTails.Proofs.PowerMarginRankBound.compact hp.1 hp.2 (lt_of_not_ge h)
  by_cases hb : 1 < p.β
  · rw [ite_eq_left hb,ite_eq_left hb]
    exact min_le_min hv (min_le_min hr (compact_cost hp.1 hb (lt_of_not_ge h)))
  · rw [ite_eq_right hb,ite_eq_right hb]
    exact min_le_min hv hr

end LongTails.Theorems.PowerMarginConvexUpperBound
