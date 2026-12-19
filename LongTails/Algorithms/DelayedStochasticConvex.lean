import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.Basic

namespace OracleTemplate.DelayedStochasticConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[ext]
structure WaitState (E : Type*) (τ : ℕ) where
  round : ℕ
  phase : Fin (τ + 1)
  point : E
  total : E

def nextPhase (τ : ℕ) (φ : Fin (τ + 1)) : Fin (τ + 1) :=
  if h : φ.val < τ then ⟨φ.val + 1, Nat.succ_lt_succ h⟩ else 0

def phaseOf (τ ℓ : ℕ) (h : ℓ ≤ τ) : Fin (τ + 1) := ⟨ℓ, Nat.lt_succ_of_le h⟩

def waitingQuery {τ : ℕ} (s : WaitState E τ) : Fin 1 × E := (0, s.point)

def waitingUpdate (η : ℝ) (τ : ℕ) (s : WaitState E τ) (reply : E) : WaitState E τ :=
  if s.phase.val = τ then
    { round := s.round + 1, phase := 0, point := s.point - η • reply,
      total := s.total + s.point }
  else
    { s with phase := nextPhase τ s.phase }

noncomputable def waitingOutput (x0 : E) {τ : ℕ} (s : WaitState E τ) : E :=
  if s.round = 0 then x0 else (s.round : ℝ)⁻¹ • s.total

noncomputable def waitingSgd (η : ℝ) (x0 : E) (τ : ℕ) : Algorithm E E E 1 where
  State := WaitState E τ
  initial _ := { round := 0, phase := 0, point := x0, total := 0 }
  query := waitingQuery
  update := waitingUpdate η τ
  output := waitingOutput x0

end OracleTemplate.DelayedStochasticConvex
