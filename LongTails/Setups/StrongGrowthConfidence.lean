import LongTails.Setups.HighDimensionalAbcNoiseNonconvex

open MeasureTheory

namespace LongTails.Setups.StrongGrowthConfidence

open OracleTemplate

structure Params where
  d : ℕ
  L : ℝ
  B : ℝ
  Δ : ℝ
  ε : ℝ
  δ : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

def Params.abc (q : Params) : HighDimensionalAbcNoiseNonconvex.Params :=
  ⟨q.d, q.L, 0, q.B, 0, q.Δ, q.ε, q.x0⟩

noncomputable def Params.model (q : Params) (Ω : Type) [MeasurableSpace Ω] :
    AbcNoiseNonconvex.Params :=
  { HighDimensionalAbcNoiseNonconvex.toGeneral q.abc with Ω := Ω, measurableΩ := ‹_› }

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance q := EuclideanSpace ℝ (Fin q.d) → ℝ
  Query q := EuclideanSpace ℝ (Fin q.d)
  Reply q := EuclideanSpace ℝ (Fin q.d)
  Output q := EuclideanSpace ℝ (Fin q.d)
  publicInput q := q
  valid q := 0 < q.L ∧ 0 ≤ q.B ∧ 0 < q.ε ∧ 0 < q.δ ∧ q.δ ≤ 1 / 16 ∧ q.ε ^ 2 ≤ q.L * q.Δ
  admissible q f O :=
    ∃ (Ω : Type) (_ : MeasurableSpace Ω), AbcNoiseNonconvex.spec.admissible (q.model Ω) f O
  successful q f output P :=
    Measurable output ∧
      1 - q.δ ≤ (P : Measure _).real {w | ‖gradient f (output w)‖ ≤ q.ε}

end LongTails.Setups.StrongGrowthConfidence
