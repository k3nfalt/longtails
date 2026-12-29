import LongTails.Proofs.LogisticTargetExecution

open OracleTemplate MeasureTheory
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace LongTails.Proofs.LogisticTargetLoss

def sufficient (p : Params) (K : ℕ) : Prop :=
  ∃ η : ℝ, ∃ w₀ : Point p, 0 < η ∧ ∀ I : Instance p, ∃ j ≤ K, loss I.val ((step I.val η)^[j] w₀) ≤ p.ε

noncomputable def optimal (p : Params) : ℕ := sInf {K | sufficient p K}

lemma stopped_iff {p : Params} (I : Instance p) (η : ℝ) (K : ℕ) (w₀ : Point p) :
    loss I.val ((stoppedStep I.val η)^[K] w₀) ≤ p.ε ↔
      ∃ j ≤ K, loss I.val ((step I.val η)^[j] w₀) ≤ p.ε := by
  refine ⟨fun h => ?_, fun ⟨_, hj, h⟩ => stopped_reaches _ _ hj h⟩
  by_contra! miss
  rw [stopped_from _ _ _ _ (fun j hj => miss j hj.le)] at h
  exact (miss K le_rfl).not_ge h

lemma bracket {D U : Params → Fin 1 → ℕ}
    (lo : NonConvergence spec D) (hi : Convergence spec U)
    {p : Params} (hp : spec.valid p) :
    D p 0 ≤ optimal p ∧ optimal p ≤ U p 0 := by
  obtain ⟨A, hh, ha⟩ := hi
  obtain ⟨η, w₀, hη, eq⟩ := ha p hp
  have good : sufficient p (U p 0) := by
    refine ⟨η, w₀, hη, fun I => (stopped_iff I η _ w₀).mp ?_⟩
    by_contra! fail
    have aux := hh p hp I (exactOracle I) (fun _ _ _ => rfl)
    let succeeds (B : Algorithm (Point p) (Point p × Bool) (Point p)) : Prop :=
      ∀ᵐ ω ∂(B.law : Measure _).prod ((exactOracle I).law : Measure _),
        loss I.val (execute (exactOracle I) B (U p) ω.1 ω.2) ≤ p.ε
    exact misses I η w₀ (U p) fail ((congrArg succeeds eq).mp aux)
  have hit : sufficient p (optimal p) := Nat.sInf_mem (s := {K | sufficient p K}) ⟨_, good⟩
  refine ⟨?_, Nat.sInf_le (s := {K | sufficient p K}) good⟩
  by_contra! small
  obtain ⟨α, v, hα, all⟩ := hit
  obtain ⟨I,O,hO,bad⟩ := lo p hp (gd p α v) ⟨α,v,hα,rfl⟩ (fun _ => optimal p)
    (fun i => by fin_cases i; exact small)
  apply bad
  apply Filter.Eventually.of_forall
  intro ω
  change loss I.val (execute O (gd p α v) (fun _ => optimal p) ω.1 ω.2) ≤ p.ε
  exact (congrArg (loss I.val) (execute_stopped p I α O hO (optimal p) v ω.1 ω.2)).le.trans
    ((stopped_iff I α _ v).mpr (all I))

end LongTails.Proofs.LogisticTargetLoss
