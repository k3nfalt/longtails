import LongTails.Setups.DelayedStochasticConvex

open MeasureTheory

namespace LongTails.Setups.DelayedStochasticConvex

open OracleTemplate

noncomputable abbrev witnessParams : Params where
  E := ℝ
  Ω := ℝ
  L := 1
  R := 1
  σ := 0
  ε := 1
  x0 := 0
  τ := 0

lemma witness_valid : spec.valid witnessParams := by
  norm_num [spec, witnessParams]

lemma witness_admissible :
    spec.admissible witnessParams (fun _ : ℝ => (0 : ℝ))
      { Seed := fun _ => ℝ
        law := ⟨Measure.infinitePi (fun _ : ℕ => (Measure.dirac (0 : ℝ) : Measure ℝ)),
          inferInstance⟩
        answer := fun _ _ _ => (0 : ℝ) } := by
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  have hμ : (μ : Measure ℝ) = Measure.dirac (0 : ℝ) := rfl
  refine ⟨0, fun _ _ => 0, μ, le_rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact convexOn_const (0 : ℝ) convex_univ
  · intro x
    simpa using hasGradientAt_const x (0 : ℝ)
  · intro x y
    simp
  · refine ⟨0, ?_, ?_⟩
    · intro x _
      simp
    · simp [witnessParams]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact measurable_const
    · intro x
      simp
    · intro x
      simp
    · intro x
      simp
    · intro x
      simp [witnessParams]

theorem exists_valid_and_admissible :
    ∃ (p : Params.{0}) (f : p.E → ℝ)
      (O : Oracle (p.E) (p.E) 1), spec.valid p ∧ spec.admissible p f O := by
  refine ⟨witnessParams, fun _ => (0 : ℝ),
    { Seed := fun _ => ℝ
      law := ⟨Measure.infinitePi (fun _ : ℕ => (Measure.dirac (0 : ℝ) : Measure ℝ)),
        inferInstance⟩
      answer := fun _ _ _ => (0 : ℝ) }, witness_valid, ?_⟩
  exact witness_admissible

end LongTails.Setups.DelayedStochasticConvex
