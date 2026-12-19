import LongTails.Setups.ConvexFiniteSumMeanSquareHessian

namespace LongTails.Setups.StrongFiniteSumHessian

open OracleTemplate
open ConvexFiniteSumMeanSquareHessian (Instance Point Reply objective)

structure Params extends ConvexFiniteSumMeanSquareHessian.Params where
  μ : ℝ

noncomputable abbrev spec : Setup where
  Params := Params
  Public := Params
  publicInput p := p
  Instance p := Instance p.toParams
  Query p := Fin p.n × Point p.toParams
  Reply p := Reply p.toParams
  Output p := Point p.toParams
  valid p := 0 < p.n ∧ 0 < p.d ∧ 0 < p.H ∧ 0 < p.μ ∧ 0 < p.R ∧ 0 < p.ε
  admissible p I O :=
    ConvexFiniteSumMeanSquareHessian.spec.admissible p.toParams I O ∧
    ConvexOn ℝ Set.univ (fun x => objective I x - p.μ / 2 * ‖x‖ ^ 2)
  successful p := ConvexFiniteSumMeanSquareHessian.spec.successful p.toParams

end LongTails.Setups.StrongFiniteSumHessian
