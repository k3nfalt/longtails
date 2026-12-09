import LongTails.GaussNewtonOracle
import Mathlib.Order.Filter.Extr

namespace LongTails.Algorithms.GaussNewton

open OracleTemplate LongTails.GaussNewtonOracle Set
noncomputable section

universe u

variable {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def step (three : Bool) (L : ℝ) (r : Reply E Y) : E := by
  classical
  let good := fun h ↦ IsMinOn (localModel three r.residual r.jacobian L) univ h ∧
    h ∈ r.jacobian.adjoint.range
  exact if h : ∃ v, good v then h.choose else 0

structure Iterate (E : Type*) where
  x : E
  certificate : E

def method (three certificate : Bool) (L ε : ℝ) : Algorithm E (Reply E Y) E where
  State := Iterate E
  initial _ := ⟨0, 0⟩
  query s := (0, s.x)
  update s r :=
    let v := step three L r
    ⟨s.x + v, if L*‖v‖ ≤ ε then s.x else s.certificate⟩
  output s := if certificate then s.certificate else s.x

end
end LongTails.Algorithms.GaussNewton
