import LongTails.Setups.PooledErrorFeedback

open OracleTemplate MeasureTheory
open LongTails.Setups.PooledErrorFeedback

namespace LongTails.Setups.ThresholdErrorFeedback

noncomputable def buffer {E : Type} [NormedAddCommGroup E] (D : ℝ) (g : E → E) :
    List E → E
  | [] => 0
  | x :: xs =>
    let w := g x + buffer D g xs
    if ‖w‖ ≤ D then w else 0

noncomputable def spec : Setup :=
  { LongTails.Setups.PooledErrorFeedback.spec with
    valid := fun p =>
      let K := ⌊Real.sqrt (p.L * p.R ^ 2 / p.ε) / 128⌋₊
      let m := 1 + ⌊p.D * p.R / (64 * p.ε * Real.sqrt K)⌋₊
      valid p ∧ 1 ≤ K ∧ 2 ^ 20 * (K * m + 1) * K ^ 5 ≤ p.d
    admissible := fun p f o =>
      smooth p f ∧ o = device (gradient f) (buffer p.D (gradient f))
    successful := fun p f output P => ∃ u, IsMinOn f Set.univ u ∧
      Integrable (fun ω => f (output ω) - f u) (P : Measure _) ∧
      (∫ ω, f (output ω) - f u ∂(P : Measure _)) ≤ p.ε }

end LongTails.Setups.ThresholdErrorFeedback
