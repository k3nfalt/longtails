import LongTails.Setups.MultiObjectiveStationarity

open MeasureTheory

namespace LongTails.Algorithms.MultiObjectiveStationarity

open LongTails.Setups.MultiObjectiveStationarity
open OracleTemplate

noncomputable abbrev uniformWeights (m : ℕ) : Fin m → ℝ := fun _ => (m : ℝ)⁻¹

noncomputable abbrev mix {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (w : Fin m → ℝ) (r : Fin m → E) : E := ∑ i, w i • r i

noncomputable abbrev bestWeightedStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (L : ℝ) (w : Fin m → ℝ)
    (s : E × E × ℝ) (r : Fin m → E) : E × E × ℝ :=
  let v := mix w r
  (s.1 - (1 / L) • v, if ‖v‖ ^ 2 ≤ s.2.2 then (s.1, ‖v‖ ^ 2) else s.2)

noncomputable def gradientOracle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (F : Fin m → E → ℝ) : Oracle E (Fin m → E) 1 where
  Seed := fun _ => Unit
  law := ⟨Measure.dirac (fun _ : ℕ => ()), inferInstance⟩
  answer := fun _ query _ => fun i => gradient (F i) query.2

noncomputable def weightedGdBest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (L Δ : ℝ) (x0 : E) (w : Fin m → ℝ) :
    Algorithm E (Fin m → E) E where
  Seed := Unit
  State := E × E × ℝ
  initial _ := (x0, x0, 2 * L * Δ)
  query := fun s => (0, s.1)
  update := bestWeightedStep L w
  output := fun s => s.2.1

end LongTails.Algorithms.MultiObjectiveStationarity
