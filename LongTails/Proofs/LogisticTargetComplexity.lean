import LongTails.Proofs.LogisticTargetExecution

open OracleTemplate MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace LongTails.Proofs.LogisticTargetLoss

def sufficient (p : Params) (K : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ I : Instance p, ∃ j ≤ K, loss I.val ((step I.val η)^[j] 0) ≤ p.ε

noncomputable def optimal (p : Params) : ℕ := sInf {K | sufficient p K}

lemma stopped_iff {p : Params} (I : Instance p) (η : ℝ) (K : ℕ) :
    loss I.val ((stoppedStep I.val η)^[K] 0) ≤ p.ε ↔
      ∃ j ≤ K, loss I.val ((step I.val η)^[j] 0) ≤ p.ε := by
  refine ⟨fun h => ?_, fun ⟨_, hj, h⟩ => stopped_reaches _ _ hj h⟩
  by_contra! miss
  rw [stopped_of_miss _ _ _ (fun j hj => miss j hj.le)] at h
  exact (miss K le_rfl).not_ge h

lemma bracket {row : Regime} {D U : Params → Fin 1 → ℕ}
    (lo : NonConvergence (spec row) D) (hi : Convergence (spec row) U)
    {p : Params} (hp : (spec row).valid p) :
    D p 0 + 1 ≤ optimal p ∧ optimal p ≤ U p 0 := by
  obtain ⟨A, hh, ha⟩ := hi
  obtain ⟨η, hη, eq⟩ := ha p hp
  have good : sufficient p (U p 0) := by
    refine ⟨η, hη, fun I => (stopped_iff I η _).mp ?_⟩
    by_contra! fail
    have aux := hh p hp I (exactOracle I) (fun _ _ _ => rfl)
    let succeeds (B : Algorithm (Point p) (Point p × Bool) (Point p)) : Prop :=
      ∀ᵐ ω ∂(B.law : Measure _).prod ((exactOracle I).law : Measure _),
        loss I.val (execute (exactOracle I) B (U p) ω.1 ω.2) ≤ p.ε
    exact misses I η (U p) fail ((congrArg succeeds eq).mp aux)
  have hit : sufficient p (optimal p) := Nat.sInf_mem (s := {K | sufficient p K}) ⟨_, good⟩
  refine ⟨?_, Nat.sInf_le (s := {K | sufficient p K}) good⟩
  by_contra! small
  obtain ⟨α, hα, all⟩ := hit
  obtain ⟨I,O,hO,bad⟩ := lo p hp (gd p α) ⟨α,hα,rfl⟩ (fun _ => optimal p)
    (fun i => by fin_cases i; exact Nat.le_of_lt_succ small)
  apply bad
  apply Filter.Eventually.of_forall
  intro ω
  change loss I.val (execute O (gd p α) (fun _ => optimal p) ω.1 ω.2) ≤ p.ε
  exact (congrArg (loss I.val) (execute_stopped p I α O hO (optimal p) ω.1 ω.2)).le.trans
    ((stopped_iff I α _).mpr (all I))

end LongTails.Proofs.LogisticTargetLoss
