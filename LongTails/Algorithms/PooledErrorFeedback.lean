import LongTails.Setups.PooledErrorFeedback

open OracleTemplate
open LongTails.Setups.PooledErrorFeedback

namespace LongTails.Algorithms.PooledErrorFeedback

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Momentum (E : Type) where
  k : ℕ
  x : E
  z : E

def mass (k : ℕ) : ℝ := (k : ℝ) * (k + 1) / 2

def center (s : Momentum E) : E :=
  (mass (s.k + 1))⁻¹ • (mass s.k • s.x + ((s.k : ℝ) + 1) • s.z)

def advance (L : ℝ) (s : Momentum E) (h : E) : Momentum E :=
  let a := (s.k : ℝ) + 1
  let z := s.z - (a / (4 * L)) • h
  ⟨s.k + 1, center s + (a / mass (s.k + 1)) • (z - s.z), z⟩

def endpoint (m : ℕ) (S : ℕ → E) : E :=
  (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, ((2 : ℝ) • S (m + i) - S (2 * i + 1))

structure State (E : Type) where
  s : Momentum E
  prev : E
  total : E
  count : ℕ
  sums : ℕ → E

def fresh (s : Momentum E) (prev total : E) : State E :=
  ⟨s, prev, total, 0, fun _ => 0⟩

def update (L : ℝ) (m : ℕ) (w : State E) (q : E) : State E :=
  let t := w.total + q
  let S := Function.update w.sums w.count t
  if w.count + 1 = 2 * m then
    let p := endpoint m S
    fresh (advance L w.s ((2 * (m : ℝ))⁻¹ • (p - w.prev))) p t
  else ⟨w.s, w.prev, t, w.count + 1, S⟩

def output (w : State E) : E := w.s.x

def method (L : ℝ) (m : ℕ) : Algorithm E E E where
  State := State E
  initial _ := fresh ⟨0, 0, 0⟩ 0 0
  query w := (0, center w.s)
  update := update L m
  output := output

end

end LongTails.Algorithms.PooledErrorFeedback
