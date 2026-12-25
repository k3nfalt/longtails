import LongTails.Setups.CorruptedStochasticStationarity
import LongTails.Proofs.Clipping
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory OracleTemplate

namespace LongTails.Algorithms.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def direction (v : E) := ‖v‖⁻¹ • v

def batch (R : ℝ) {m : ℕ} (y : Fin m → E) :=
  (1 / (m : ℝ)) • ∑ i, clip R (y i)

def point (x : E) (η R : ℝ) (m : ℕ) (y : ℕ → E) : ℕ → E
  | 0 => x
  | t + 1 => point x η R m y t -
      η • direction (batch R (fun i : Fin m => y (t * m + i.val)))

def method (x : E) (η R : ℝ) (m N : ℕ) : Algorithm E E E where
  Seed := Fin (N + 1)
  law := ⟨(PMF.uniformOfFintype (Fin (N + 1))).toMeasure, inferInstance⟩
  State := Fin (N + 1) × ℕ × (ℕ → E)
  initial j := (j, 0, fun _ => 0)
  query s := (0, point x η R m s.2.2 (s.2.1 / m))
  update s v := (s.1, s.2.1 + 1, Function.update s.2.2 s.2.1 v)
  output s := point x η R m s.2.2 s.1.val

def scale (q : Params) := 1 + q.L * q.Δ / q.ε ^ 2

def noise (q : Params) := q.σ ^ 2 / q.ε ^ 2

def radius (q : Params) := 2 ^ 18 * q.ε * (Real.sqrt (scale q) + noise q)

def width (q : Params) :=
  ⌈2 ^ 32 * (1 + noise q + q.k * (Real.sqrt (scale q) + noise q) / scale q)⌉₊

def rounds (q : Params) := ⌈256 * scale q⌉₊

def algorithm (q : Params) :=
  method q.x0 (q.ε / (8 * q.L)) (radius q) (width q) (rounds q)

end

end LongTails.Algorithms.CorruptionClippedSearch
