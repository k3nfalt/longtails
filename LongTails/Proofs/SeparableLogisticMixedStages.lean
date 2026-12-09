import LongTails.Proofs.SeparableLogisticMixedSensitivity

namespace LongTails.Proofs.SeparableLogisticMixedStages

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity

structure Timing (δ τ : ℝ) (P N : ℕ) : Prop where
  noise : 0 < τ
  small : τ ≤ δ/2^20
  tail : ((1-δ)^2)^P ≤ 1/2^22
  floor : 100*τ ≤ ((1-δ)^2)^P*δ
  count : (N:ℝ)*δ ≤ 1/2^20

noncomputable def orbit (f : Frame) (h : ℝ) (P : ℕ) (ω : ℕ → Tape) : ℕ → State
  | 0 => ⟨0,0,h⟩
  | j+1 => after f (orbit f h P ω j) (ω j) P


end LongTails.Proofs.SeparableLogisticMixedStages
