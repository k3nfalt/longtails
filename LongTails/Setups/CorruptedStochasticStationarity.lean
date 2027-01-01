import LongTails.Setups.HighDimensionalAbcNoiseNonconvex

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Params where
  d : ℕ
  L : ℝ
  Δ : ℝ
  σ : ℝ
  ε : ℝ
  k : ℕ
  x0 : Space d

variable {E : Type} [MeasurableSpace E]

abbrev Tape (O : Oracle E E) := (i : ℕ) → O.Seed i

def history (x y : ℕ → E) (n : ℕ) :=
  (List.range n).map fun i => (((0 : Fin 1), x i), y i)

def reply (O : Oracle E E) (w : Tape O) (x y : ℕ → E) (n : ℕ) :=
  O.answer (history x y n) (0, x n) (w (history x y n).length)

def changes (g : E → ℝ → E) (ξ : ℕ → ℝ) (x y : ℕ → E) (n : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range n, if y i = g (x i) (ξ i) then 0 else 1

structure Stream (O : Oracle E E) (g : E → ℝ → E) (p : Measure ℝ)
    (ξ : ℕ → Tape O → ℝ) (k : ℕ) : Prop where
  iid : StochasticGeneralizedSmoothAndConvex.IID ξ p O.law
  fresh : ∀ n, IndepFun (fun w : Tape O => fun i : Fin n => w i)
    (fun w => fun j : ℕ => ξ (n + j) w) (O.law : Measure _)
  meas : ∀ n, Measurable (fun z : Tape O × (ℕ → E) × (ℕ → E) =>
    reply O z.1 z.2.1 z.2.2 n)
  cap : ∀ᵐ w ∂(O.law : Measure _), ∀ (x y : ℕ → E) (n : ℕ),
    (∀ i < n, y i = reply O w x y i) → changes g (fun i => ξ i w) x y n ≤ k

def clean (q : Params) : HighDimensionalAbcNoiseNonconvex.Params :=
  ⟨q.d, q.L, 0, 0, q.σ ^ 2, q.Δ, q.ε, q.x0⟩

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance q := Space q.d → ℝ
  Query q := Space q.d
  Reply q := Space q.d
  Output q := Space q.d
  publicInput q := q
  valid q := 0 < q.L ∧ 0 ≤ q.Δ ∧ 0 ≤ q.σ ∧ 0 < q.ε
  admissible q f O :=
    ∃ (g : Space q.d → ℝ → Space q.d) (p : ProbabilityMeasure ℝ)
      (ξ : ℕ → Tape O → ℝ) (a : ℝ),
      Stream O g p ξ q.k ∧
      (∀ x, HasGradientAt f (gradient f x) x) ∧
      (∀ x y, ‖gradient f x - gradient f y‖ ≤ q.L * ‖x - y‖) ∧
      (∀ x, a ≤ f x) ∧ f q.x0 - a ≤ q.Δ ∧
      Measurable (Function.uncurry g) ∧
      (∀ x, Integrable (g x) p) ∧
      (∀ x, ∫ ω, g x ω ∂p = gradient f x) ∧
      (∀ x, Integrable (fun ω => ‖g x ω - gradient f x‖ ^ 2) p) ∧
      (∀ x, ∫ ω, ‖g x ω - gradient f x‖ ^ 2 ∂p ≤ q.σ ^ 2)
  successful q f output P :=
    Measurable output ∧
      Integrable (fun w => ‖gradient f (output w)‖) (P : Measure _) ∧
      ∫ w, ‖gradient f (output w)‖ ∂(P : Measure _) ≤ q.ε

end

end LongTails.Setups.CorruptedStochasticStationarity
