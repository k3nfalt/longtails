import LongTails.Setups.MeanLogistic
import LongTails.Algorithms.JointLogistic
import Mathlib.Probability.Distributions.Uniform

open LongTails.Setups.MeanLogistic
open LongTails.Algorithms.JointLogistic (positive)
open MeasureTheory

namespace LongTails.Algorithms.RandomLogisticGrid

noncomputable section

def width (p : Params) (T : ℕ) : ℕ :=
  ⌈((p.n : ℝ) * (T+1)^(p.n : ℕ)) / p.δ⌉₊ + 1

abbrev Grid (p : Params) (T : ℕ) := Fin p.d → Fin (width p T)

instance (p : Params) (T : ℕ) : NeZero (width p T) := ⟨Nat.succ_ne_zero _⟩

def spacing (p : Params) (T : ℕ) : ℝ := p.R / (p.d * (width p T : ℝ))

def gap (p : Params) (T : ℕ) : ℝ := spacing p T * p.γ / (8 * p.d)

def scale (p : Params) (T : ℕ) : ℝ :=
  let b := gap p T
  (1/p.ε + (p.n : ℝ) * (T+1) * p.R^2 / b) / b

def start (p : Params) (T : ℕ) (s : Grid p T) : Point p :=
  ∑ j, EuclideanSpace.single j (spacing p T * (s j).val)

def draw (p : Params) (T : ℕ) (s : Grid p T) : Seed p :=
  (positive (p.n * scale p T), scale p T • start p T s)

def gridLaw (p : Params) (T : ℕ) : ProbabilityMeasure (Seed p) :=
  ProbabilityMeasure.map (⟨(PMF.uniformOfFintype (Grid p T)).toMeasure, inferInstance⟩ :
    ProbabilityMeasure (Grid p T)) (draw p T)

end

end LongTails.Algorithms.RandomLogisticGrid
