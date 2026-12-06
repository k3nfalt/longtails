import LongTails.GaussNewtonOracle
import LongTails.Proofs.GaussNewton.CGModel

open OracleTemplate LongTails.GaussNewtonOracle
open GaussNewtonJMLR.CG
noncomputable section
namespace LongTails.Algorithms.InexactGaussNewton

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def direction (L : ℝ) (r : Reply E Y) : E := by
  classical
  let κ := condition r.residual r.jacobian L
  let j := ⌈Real.sqrt κ/4 * Real.log (8*κ+4)⌉₊
  exact if r.residual = 0 then 0 else
    (iterate (hessian r.residual r.jacobian L) (-(‖r.residual‖⁻¹ • r.jacobian.adjoint r.residual)) j).x

def method (L : ℝ) : Algorithm E (Reply E Y) E where
  State := E
  initial _ := 0
  query x := (0,x)
  update x r := x + direction L r
  output x := x

end LongTails.Algorithms.InexactGaussNewton
