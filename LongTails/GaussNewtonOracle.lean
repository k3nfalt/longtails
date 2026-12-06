import Mathlib.Analysis.Calculus.FDeriv.Basic
import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace LongTails.GaussNewtonOracle

open OracleTemplate

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable (E Y : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure Instance where
  F : E → Y
  J : E → E →L[ℝ] Y

structure Reply where
  residual : Y
  jacobian : E →L[ℝ] Y
  value : E → Y

variable {E Y} [CompleteSpace E] [CompleteSpace Y]

def localModel (three : Bool) (r : Y) (J : E →L[ℝ] Y) (L : ℝ) (v : E) : ℝ := by
  classical
  exact (if three = true ∧ r ≠ 0 then (‖r‖^2 + ‖r + J v‖^2) / (2*‖r‖)
    else ‖r + J v‖) + L/2*‖v‖^2

def Smooth (I : Instance E Y) (L : ℝ) : Prop :=
  (∀ x, HasFDerivAt I.F (I.J x) x) ∧ (∀ x y, ‖I.J x - I.J y‖ ≤ L*‖x-y‖)

def seen (rows : ℕ → Y → E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ i < k, ∃ u, rows i u = v}

def memory (r : ℕ → Reply E Y) (k : ℕ) : Submodule ℝ E :=
  seen (fun i ↦ (r i).jacobian.adjoint) k

def state (A : Algorithm E (Reply E Y) E) (s : A.Seed) (r : ℕ → Reply E Y) : ℕ → A.State
  | 0 => A.initial s
  | k + 1 => A.update (state A s r k) (r k)

def SpanAlgorithm (A : Algorithm E (Reply E Y) E) : Prop :=
  ∀ s r k, (A.query (state A s r k)).2 ∈ memory r k ∧ A.output (state A s r k) ∈ memory r k

abbrev History (E Y : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :=
  List ((Fin 1 × E) × Reply E Y)

def available (h : History E Y) (J : E →L[ℝ] Y) : Submodule ℝ E :=
  Submodule.span ℝ {v | (∃ u, J.adjoint u = v) ∨
    ∃ entry ∈ h, ∃ u, entry.2.jacobian.adjoint u = v}

noncomputable def answer (I : Instance E Y) (h : History E Y) (x : E) : Reply E Y := by
  classical
  exact ⟨I.F x, I.J x, fun v ↦ if v ∈ available h (I.J x) then I.F v else 0⟩

def Exact (I : Instance E Y) (O : Oracle E (Reply E Y)) : Prop :=
  ∀ h q s, O.answer h q s = answer I h q.2

noncomputable def oracle (I : Instance E Y) : Oracle E (Reply E Y) where
  answer h q _ := answer I h q.2

end LongTails.GaussNewtonOracle
