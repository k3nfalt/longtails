import Mathlib.Algebra.Order.Floor.Semifield
import LongTails.Setups.PowerMarginConvex
import LongTails.Proofs.PowerMarginSaturation
import LongTails.Proofs.PowerMarginPanelThreshold

open Real OracleTemplate LongTails.Setups.PowerMarginConvex

namespace LongTails.Theorems.PowerMarginConvexLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let b := min p.β 1
  let a := min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6)
  let T := (p.d:ℝ)^(1+b) / (p.κ * p.ε^p.β)^2
  let B := (a/p.ε)^(4*b-2*p.β)
  if 8*p.ε ≤ a then
    let L := log (8*p.d)
    let C := min (p.d:ℝ) ((a/p.ε)^2)
    let H := (b*p.d/L)^(1+b/2)*C^(1-p.β/2) / (2^140*p.κ*p.ε^p.β)
    let D := min (p.d:ℝ) (a/p.ε)
    let J := T*(D^(1-2*p.β)/(2^140*L^b))
    let V := max (max (T/2^119 * min B ((p.d:ℝ)^(1-p.β/(2*b)))) H) J
    let F := min ((p.d:ℝ)^2/2^30) (T*(a/p.ε)^2/(2^1304*L^29))
    let R := 2^20/p.β * log (8*p.d/(p.κ*(p.ε*√C)^p.β))
    let P := T*(C^(1-p.β)/(2^1000*R^96))
    ⌊if p.β < 1/2 then max V P else if p.β < 1 then max V F else V⌋₊ + 1
  else if p.ε < (p.G:ℝ) then
    let q := min (1-p.ε/p.G) (a/p.G)
    ⌊(p.d:ℝ)^(1+b) * q^6 / 2^60⌋₊ + 1
  else 0

theorem result : NonConvergence LongTails.Setups.PowerMarginConvex.spec budget := by
  intro p hp A _ c hc
  have hh := hc 0
  unfold budget at hh
  dsimp only at hh
  split at hh
  next h =>
    rw [show c = fun _ => c 0 from funext fun i => congrArg c (Subsingleton.elim i 0)]
    split at hh
    next hb =>
      rw [max_def] at hh
      split at hh
      · exact LongTails.Proofs.PowerMarginPanel.threshold hp.1 hp.2 rfl rfl h rfl rfl hb rfl A
          (Nat.lt_succ_iff.mp hh)
      · exact LongTails.Proofs.PowerMarginCenteredCost.threshold hp.1 hp.2 rfl rfl h rfl rfl rfl rfl A
          (Nat.lt_succ_iff.mp hh)
    next hb =>
      split at hh
      next hu =>
        rw [max_def] at hh
        split at hh
        · exact LongTails.Proofs.PowerMarginTuning.threshold hp.1 hp.2 rfl rfl h rfl rfl
            (le_of_not_gt hb) hu A (Nat.lt_succ_iff.mp hh)
        · exact LongTails.Proofs.PowerMarginCenteredCost.threshold hp.1 hp.2 rfl rfl h rfl rfl rfl rfl A
            (Nat.lt_succ_iff.mp hh)
      next =>
        exact LongTails.Proofs.PowerMarginCenteredCost.threshold hp.1 hp.2 rfl rfl h rfl rfl rfl rfl A
          (Nat.lt_succ_iff.mp hh)
  next =>
    split at hh
    next he =>
      rw [show c = fun _ => c 0 from funext fun i => congrArg c (Subsingleton.elim i 0)]
      exact LongTails.Proofs.PowerMarginSaturation.failure hp.1 hp.2 he rfl rfl A
        (Nat.lt_succ_iff.mp hh)
    next => exact (Nat.not_lt_zero _ hh).elim

end LongTails.Theorems.PowerMarginConvexLowerBound
