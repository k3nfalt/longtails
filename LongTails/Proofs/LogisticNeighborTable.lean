import LongTails.Proofs.LogisticTargetComplexity
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Theorems.LogisticTargetLossSimple
import LongTails.Theorems.LogisticTargetLossSimpleLowerBound

open Real OracleTemplate
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.LogisticTargetLoss (optimal bracket)

namespace LongTails.Proofs.LogisticNeighbor

lemma table {p : Params} (hp : spec.valid p) :
    let q : LongTails.Setups.SeparableLogisticLossGD.Params := ⟨p.n, p.n, p.ε, p.γ, p.R⟩
    LogisticTargetLossSimpleLowerBound.budget q (0 : Fin 1) + 1 ≤ optimal p ∧
      optimal p ≤ LogisticTargetLossSimple.budget q (0 : Fin 1) :=
  bracket (SeparableLogisticDimension.square_lower LogisticTargetLossSimpleLowerBound.result)
    (SeparableLogisticDimension.square_upper LogisticTargetLossSimple.result) hp

lemma row_four {p : Params} (hp : spec.valid p) (fine : (p.n : ℝ) < 1/sqrt p.ε)
    (hn : 2^91*log (1/sqrt p.ε) ≤ (p.n : ℝ))
    (gate : max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2)
    (room : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let H := 1/sqrt p.ε
    let L := log H
    let κ := (p.R/p.γ)^2
    κ*H/(2^64*exp 500*sqrt L) < (optimal p : ℝ) ∧ optimal p ≤ ⌈2144*κ*H⌉₊ := by
  obtain ⟨hk,hc⟩ := max_le_iff.mp gate
  have nb : ¬ (p.R/p.γ)^2 < min ((log (1/sqrt p.ε))^3) (1/sqrt p.ε) :=
    fun h => hc.not_gt (lt_min_iff.mp h).1
  obtain ⟨lo,hi⟩ := table hp
  simp only [LogisticTargetLossSimpleLowerBound.budget, LogisticTargetLossSimple.budget,
    ite_eq_right fine.not_ge, ite_eq_left hn, ite_eq_right hk.not_gt,
    ite_eq_right nb, ite_eq_left room] at lo hi
  exact ⟨(Nat.lt_floor_add_one _).trans_le (by exact_mod_cast lo),hi⟩

end LongTails.Proofs.LogisticNeighbor
