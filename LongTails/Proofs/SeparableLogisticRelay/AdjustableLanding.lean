import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
import LongTails.Proofs.SeparableLogisticRelay.AdjustableGuard
import LongTails.Proofs.SeparableLogisticRelay.AdjustableReplay
import LongTails.Proofs.SeparableLogisticRelay.AdjustableSplice
namespace LogisticUniformCollision.Adjustable
open Replay Real Set LongTails.Proofs.SeparableLogisticMixedRows
noncomputable def penalty (B δ E:ℝ):=(1+3*B)*((1+3*B)*E+3*exp (-(B*(δ/8))))+3*exp (-(B*(δ/8)))
end LogisticUniformCollision.Adjustable
