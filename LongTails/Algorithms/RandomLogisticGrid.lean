import LongTails.Setups.SeparableLogisticLossGDExpectation
import LongTails.Algorithms.JointLogistic
import Mathlib.Probability.Distributions.Uniform

open LongTails.Setups.SeparableLogisticLossGDExpectation
open LongTails.Algorithms.JointLogistic (positive)
open MeasureTheory

namespace LongTails.Algorithms.RandomLogisticGrid

noncomputable section

def width (p : Params) (δ : ℝ) (T : ℕ) : ℕ :=
  ⌈((p.n : ℝ) * (T+1)^(p.n : ℕ)) / δ⌉₊ + 1

abbrev Grid (p : Params) (δ : ℝ) (T : ℕ) := Fin p.d → Fin (width p δ T)

instance (p : Params) (δ : ℝ) (T : ℕ) : NeZero (width p δ T) := ⟨Nat.succ_ne_zero _⟩

def spacing (p : Params) (δ : ℝ) (T : ℕ) : ℝ := p.R / (p.d * (width p δ T : ℝ))

def gap (p : Params) (δ : ℝ) (T : ℕ) : ℝ := spacing p δ T * p.γ / (8 * p.d)

def scale (p : Params) (δ : ℝ) (T : ℕ) : ℝ :=
  let b := gap p δ T
  (1/p.ε + (p.n : ℝ) * (T+1) * p.R^2 / b) / b

def start (p : Params) (δ : ℝ) (T : ℕ) (s : Grid p δ T) : Point p :=
  ∑ j, EuclideanSpace.single j (spacing p δ T * (s j).val)

def draw (p : Params) (δ : ℝ) (T : ℕ) (s : Grid p δ T) : Seed p :=
  (positive (p.n * scale p δ T), scale p δ T • start p δ T s)

def gridLaw (p : Params) (δ : ℝ) (T : ℕ) : ProbabilityMeasure (Seed p) :=
  ProbabilityMeasure.map (⟨(PMF.uniformOfFintype (Grid p δ T)).toMeasure, inferInstance⟩ :
    ProbabilityMeasure (Grid p δ T)) (draw p δ T)

end

end LongTails.Algorithms.RandomLogisticGrid
