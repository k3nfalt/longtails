import LongTails.GaussNewtonInner

open OracleTemplate MeasureTheory Set
open LongTails.GaussNewtonOracle (Vec)
namespace LongTails.Setups.GaussNewtonKrylovGain

structure Params where
  M : ℝ
  f : ℝ
  κ : ℝ

noncomputable abbrev Params.dimension (p : Params) : ℕ := ⌊Real.sqrt (p.κ/8)⌋₊ + 1

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonInner.Instance (Vec p.dimension) (Vec p.dimension)
  Query p := Option (Vec p.dimension)
  Reply p := Vec p.dimension
  Output p := Vec p.dimension
  publicInput p := p
  valid p := 0 < p.M ∧ 0 < p.f ∧ 8 ≤ p.κ
  admissible p I O := ‖I.r‖ = p.f ∧ 1+‖I.J‖^2/(p.M*p.f) = p.κ ∧
    IsMinOn (GaussNewtonInner.objective I p.M) univ I.z ∧
    GaussNewtonInner.objective I p.M I.z < GaussNewtonInner.objective I p.M 0 ∧
    GaussNewtonInner.Exact I p.M O
  successful p I out P := ∀ᵐ ω ∂(P : Measure _),
    let Q := GaussNewtonInner.objective I p.M
    2/3*(Q 0-Q I.z) ≤ Q 0-Q (out ω)
  allowedAlgorithm _ := GaussNewtonInner.SpanAlgorithm

end LongTails.Setups.GaussNewtonKrylovGain
