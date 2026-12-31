import LongTails.Proofs.PowerMarginPanelHard
import LongTails.Proofs.PowerMarginPanelAngle
import LongTails.Proofs.PowerMarginPanelRowsBound
import LongTails.Proofs.PowerMarginPanelNoise

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

variable {n : ℕ} {M L D : ℝ}
set_option exponentiation.threshold 1400

namespace Beam

namespace Field

variable (F : Field p a M L D k n)

include F

lemma conclude : PowerMarginPolicy.Hard p F.transfer n := by
  let δ := 1024*L^2*noise p a
  have hδ : 0 ≤ δ := by have := F.toBeam.noise_pos; unfold δ; positivity
  let C := Meter.setup L δ F.depth_large hδ
  have hm := F.many
  have hc := F.calls
  rw [F.size] at hm hc
  have hl : C.Limit k p.d n :=
    Meter.ready F.depth_large hδ F.horizons.1 F.horizons.2 F.tail hm hc
  let : NeZero k := ⟨Nat.ne_of_gt F.nz⟩
  exact F.toBeam.hard C (by change _ ≤ exp L; nlinarith [F.high_exp,F.in_dim,F.dim]) hl rfl F.tape F.control F.accuracy

end Field

end Beam

end LongTails.Proofs.PowerMarginPanel
