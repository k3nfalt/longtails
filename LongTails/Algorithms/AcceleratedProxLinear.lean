import LongTails.GaussNewtonOracle
import Mathlib.Order.Filter.Extr

noncomputable section
namespace LongTails.Algorithms.ProxLinear

open OracleTemplate LongTails.GaussNewtonOracle
universe u
variable {E Y R : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace E] [CompleteSpace Y]

structure Iterate (E : Type*) where
  x : E
  u : E
  A : ℝ

def start (w : E) : Iterate E := ⟨w, w, 0⟩

def weight (L A : ℝ) : ℝ := (1+Real.sqrt (1+4*L*A))/(2*L)

def average (L : ℝ) (t : Iterate E) (v : E) : E :=
  let a := weight L t.A
  (t.A/(t.A+a)) • t.x + (a/(t.A+a)) • v

def advance (L : ℝ) (prox : E → E → ℝ → R → E) (t : Iterate E) (r : R) : Iterate E :=
  let a := weight L t.A
  let v := prox (average L t t.u) t.u a r
  ⟨average L t v, v, t.A+a⟩

def accelerated (L : ℝ) (prox : E → E → ℝ → R → E) : Algorithm E R E where
  State := Iterate E
  initial _ := start 0
  query t := (0, average L t t.u)
  update := advance L prox
  output t := t.x

def plain (L : ℝ) (prox : E → E → ℝ → R → E) : Algorithm E R E where
  State := E
  initial _ := 0
  query t := (0, t)
  update t := prox t t (1/L)
  output t := t

def IsProxPoint (m : E → ℝ) (a : ℝ) (v p : E) : Prop :=
  ∀ z, a*m p + ‖p-v‖^2/2 ≤ a*m z + ‖z-v‖^2/2

def compositeProx (h : Y → ℝ) (x v : E) (a : ℝ) (r : Reply E Y) : E := by
  classical
  let m := fun z ↦ h (r.residual + r.jacobian (z-x))
  let good := fun p ↦ IsProxPoint m a v p ∧ p-v ∈ r.jacobian.adjoint.range
  exact if ex : ∃ p, good p then ex.choose else v

end LongTails.Algorithms.ProxLinear
