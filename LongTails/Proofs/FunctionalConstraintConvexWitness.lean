import LongTails.Setups.FunctionalConstraintConvex

open MeasureTheory

namespace LongTails.Setups.FunctionalConstraintConvex

open OracleTemplate

noncomputable abbrev witnessParams : Params where
  E := ℝ
  L := 1
  R := 1
  ε := 1
  x0 := 0

lemma witness_valid : spec.valid witnessParams := by
  norm_num [spec, witnessParams]

theorem exists_valid_and_admissible :
    ∃ (p : Params.{0}) (I : (p.E → ℝ) × (p.E → ℝ))
      (O : Oracle (p.E) (p.E × p.E × ℝ) 1),
      spec.valid p ∧ spec.admissible p I O := by
  refine ⟨witnessParams, (fun _ => (0 : ℝ), fun _ => (-1 : ℝ)),
    { answer := fun _ (_, x) seed => ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) }, witness_valid, ?_⟩
  dsimp only [spec, witnessParams]
  refine ⟨convexOn_const _ convex_univ, convexOn_const _ convex_univ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa [gradient_const] using hasGradientAt_const x (0 : ℝ)
  · intro x
    simpa [gradient_const] using hasGradientAt_const x (-1 : ℝ)
  · intro x y
    simp
  · intro x y
    simp
  · intro x
    simp
  · intro x y
    simp
  · intro x
    simp
  · exact ⟨0, by
      refine ⟨fun x _ => by simp, by simp, by simp⟩⟩
  · exact ⟨0, by simp⟩
  · intro history q seed
    simp

end LongTails.Setups.FunctionalConstraintConvex
