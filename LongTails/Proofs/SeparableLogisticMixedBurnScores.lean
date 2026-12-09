import LongTails.Proofs.SeparableLogisticMixedBurn
import LongTails.Proofs.SeparableLogisticMixedEpoch
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticMixedBurnScores

open SeparableLogisticMixedBurn SeparableLogisticMixedEpoch

noncomputable def pos (f : Frame) (x : SeparableLogisticMixedBurn.State) :=
  f.advance ⟨0,0,0⟩ ((x.t+x.u+x.v:ℝ)/2) ((x.u:ℝ)/2) ((x.v:ℝ)/2)


end LongTails.Proofs.SeparableLogisticMixedBurnScores
