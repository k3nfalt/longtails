import LongTails.Template
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Setups.PermutationCoordinateDescent

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Hessian (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

structure Problem where
  n : ℕ
  [nonzero : NeZero n]
  σ : ℝ
  x0 : Point n

attribute [instance] Problem.nonzero

def Problem.Valid (p : Problem) : Prop :=
  0 < p.σ ∧ p.σ ≤ 1 ∧ p.x0 ≠ 0

def Problem.accepts (p : Problem) (A : Hessian p.n) : Prop :=
  (∀ i, A i i = 1) ∧ (A - p.σ • (1 : Hessian p.n)).PosSemidef ∧
  ∃ v : Point p.n, v ≠ 0 ∧ A.mulVec v = p.σ • v

def Order (n : ℕ) := Equiv.Perm (Fin n)

instance (n : ℕ) : Fintype (Order n) := inferInstanceAs (Fintype (Equiv.Perm (Fin n)))
instance (n : ℕ) : Nonempty (Order n) := ⟨Equiv.refl _⟩
instance (n : ℕ) : MeasurableSpace (Order n) := ⊤
instance (n : ℕ) : MeasurableSingletonClass (Order n) := ⟨fun _ => trivial⟩

abbrev Orders (n : ℕ) := ℕ → Order n

def orderLaw (n : ℕ) : ProbabilityMeasure (Orders n) :=
  ⟨Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Order n)).toMeasure), inferInstance⟩

variable {n : ℕ} [NeZero n]

def coordinate (π : Orders n) (t : ℕ) : Fin n :=
  let perm : Equiv.Perm (Fin n) := π (t / n)
  perm ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩

def rpcd (x0 : Point n) : Algorithm (Fin n × Point n) ℝ (Point n) where
  Seed := Orders n
  law := orderLaw n
  State := Orders n × ℕ × Point n
  initial π := (π, 0, x0)
  query s := (0, (coordinate s.1 s.2.1, s.2.2))
  update s g :=
    let i := coordinate s.1 s.2.1
    let x := s.2.2
    (s.1, s.2.1 + 1, Function.update x i (x i - g))
  output s := s.2.2

def squaredDistance {d : ℕ} (x : Point d) : ℝ := ∑ i, (x i) ^ 2

structure Params extends Problem where
  ε : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Problem
  Instance p := Hessian p.n
  Query p := Fin p.n × Point p.n
  Reply _ := ℝ
  Output p := Point p.n
  publicInput := Params.toProblem
  valid p := p.Valid ∧ 0 < p.ε
  allowedAlgorithm p alg := alg = rpcd p.x0
  admissible p A oracle :=
    p.accepts A ∧ ∀ history i x seed, oracle.answer history (0, (i, x)) seed = A.mulVec x i
  successful p _ out P :=
    Integrable (fun ω => squaredDistance (out ω)) (P : Measure _) ∧
    (∫ ω, squaredDistance (out ω) ∂(P : Measure _)) ≤ p.ε * squaredDistance p.x0

end LongTails.Setups.PermutationCoordinateDescent
