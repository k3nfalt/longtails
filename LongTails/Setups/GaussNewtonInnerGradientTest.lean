import LongTails.GaussNewtonInner

open OracleTemplate MeasureTheory Set
open LongTails.GaussNewtonOracle (Vec)
namespace LongTails.Setups.GaussNewtonInnerGradientTest

structure Params where
  n : ℕ
  m : ℕ
  M : ℝ
  κ : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonInner.Instance (Vec p.n) (Vec p.m)
  Query p := Option (Vec p.n)
  Reply p := Vec p.n
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.M ∧ 1 ≤ p.κ
  admissible p I O := 0 < ‖I.r‖ ∧ 1+‖I.J‖^2/(p.M*‖I.r‖) = p.κ ∧
    IsMinOn (GaussNewtonInner.objective I p.M) univ I.z ∧ GaussNewtonInner.Exact I p.M O
  successful p I out P := ∀ᵐ ω ∂(P : Measure _),
    let Q := GaussNewtonInner.objective I p.M
    ‖GaussNewtonInner.gradient I p.M (out ω)‖^2 ≤ p.M*(Q 0 - Q (out ω))

end LongTails.Setups.GaussNewtonInnerGradientTest
