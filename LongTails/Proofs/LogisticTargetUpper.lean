import LongTails.Proofs.LogisticTargetExecution
import LongTails.Proofs.SeparableLogisticInitialAccuracy
import LongTails.Proofs.SeparableLogisticBinomialHitting
import LongTails.Proofs.SeparableLogisticFiniteHorizon
import LongTails.Proofs.SeparableLogisticUpperExecution

open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma later {p : Params} (D : Data p) (η : ℝ) {k K : ℕ} (hk : k ≤ K)
    (h : loss D ((stoppedStep D η)^[k] 0) ≤ p.ε) :
    loss D ((stoppedStep D η)^[K] 0) ≤ p.ε := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (by simp [stoppedStep, h])]
  exact h

lemma low_hit (p : Params) (hp : (rowSpec .low).valid p) (I : Instance p) :
    let κ := (p.R / p.γ)^2
    let Δ := Real.log 2 - p.ε
    let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
    let U := if Δ ≤ 1/32 then ⌈1024*κ*Δ⌉₊ else ⌈2144*κ*M⌉₊
    let η := LongTails.Algorithms.LogisticTargetLoss.stepSize .low p
    0 < η ∧ loss I.val ((stoppedStep I.val η)^[U] 0) ≤ p.ε := by
  obtain ⟨⟨⟨ep, gp, _⟩, eu⟩, _, _, room⟩ := hp
  obtain ⟨rp, _⟩ := SeparableLogisticNormalization.rows_scaled I gp
  change 1/Real.sqrt p.ε ≤ (p.n : ℝ) at room
  dsimp only [LongTails.Algorithms.LogisticTargetLoss.stepSize]
  split_ifs with near
  · exact ⟨by positivity, stopped_reaches _ _ le_rfl
      (SeparableLogisticInitialAccuracy.near_horizon I gp eu near)⟩
  · exact ⟨SeparableLogisticUpperExecution.rate_pos I ep gp, by
      simpa only [ite_eq_right eu.not_ge, max_eq_left room] using
        SeparableLogisticUpperExecution.succeeds I ep gp⟩

lemma high_hit {p : Params} (I : Instance p) (ep : 0 < p.ε) (eu : p.ε < Real.log 2)
    (gp : 0 < p.γ) (hn : (p.n : ℝ) ≤ 1/Real.sqrt p.ε) :
    let κ := (p.R/p.γ)^2
    let U := ⌈2144*κ*(1/Real.sqrt p.ε)⌉₊
    0 < standardRate p ∧ loss I.val ((stoppedStep I.val (standardRate p))^[U] 0) ≤ p.ε := by
  refine ⟨SeparableLogisticUpperExecution.rate_pos I ep gp, ?_⟩
  have h := SeparableLogisticUpperExecution.succeeds I ep gp
  rw [ite_eq_right eu.not_ge, max_eq_right hn] at h
  apply later _ _ (Nat.ceil_mono _) h
  exact mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)

lemma sample_hit {p : Params} (I : Instance p) (ep : 0 < p.ε) (gp : 0 < p.γ) :
    let m := min (1/2) ((p.n : ℝ)*p.ε/2)
    let g := p.γ/(2*p.R)
    let U := count g m p.n p.n
    let η := LongTails.Algorithms.LogisticTargetLoss.stepSize .fewSamples p
    0 < η ∧ loss I.val ((stoppedStep I.val η)^[U] 0) ≤ p.ε := by
  have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
  have np : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  obtain ⟨j, hj, h⟩ := SeparableLogisticFiniteHorizon.reaches I gp ep
  refine ⟨?_, stopped_reaches _ _ hj.le h⟩
  dsimp only [LongTails.Algorithms.LogisticTargetLoss.stepSize, scale]
  apply div_pos (mul_pos (lt_of_lt_of_le _ (le_max_left ..)) np) (sq_pos_of_pos rp)
  exact div_pos (by norm_num) (lt_min (by norm_num) (by positivity))

end LongTails.Proofs.LogisticTargetLoss
