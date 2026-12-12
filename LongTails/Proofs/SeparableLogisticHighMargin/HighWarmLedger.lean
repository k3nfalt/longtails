import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
import LongTails.Proofs.SeparableLogisticPlanarShooting
namespace LogisticUniformCollision.HighWarm
open Real Replay Param Set
noncomputable def centre (t:ℕ):ℝ:= -(94/100)-(t%26:ℕ)/25
lemma center_bounds (t:ℕ):centre t∈Icc (-(194/100):ℝ) (-(94/100)):=by
  have z:(t%26:ℕ)<26:=Nat.mod_lt _ (by decide)
  have le:((t%26:ℕ):ℝ)≤25:=by exact_mod_cast (show t%26≤25 by omega)
  dsimp only [centre];constructor <;> linarith only [le,Nat.cast_nonneg (t%26) (α:=ℝ)]
lemma centre_next (t:ℕ):
    centre (t+1) = centre t + if t%26=25 then 1 else -(1/25):=by
  dsimp only [centre];by_cases p:t%26=25
  · have q:(t+1)%26=0:=by omega
    simp [p,q]
  · have q:(t+1)%26=t%26+1:=by omega
    simp [p,q];ring
end LogisticUniformCollision.HighWarm
