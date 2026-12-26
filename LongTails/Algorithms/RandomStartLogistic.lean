import LongTails.Setups.RandomStartLogistic
import LongTails.Algorithms.LogisticTargetLoss
import Mathlib.Probability.Distributions.Uniform

open LongTails.Setups.RandomStartLogistic
open MeasureTheory

namespace LongTails.Algorithms.RandomStartLogistic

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

def positive (η : ℝ) : Set.Ioi (0 : ℝ) :=
  if h : 0 < η then ⟨η, h⟩ else ⟨1, by exact (zero_lt_one : (0:ℝ) < 1)⟩

def draw (p : Params) (T : ℕ) (s : Grid p T) : Seed p :=
  (positive (p.n * scale p T), scale p T • start p T s)

def gridLaw (p : Params) (T : ℕ) : ProbabilityMeasure (Seed p) :=
  ProbabilityMeasure.map (⟨(PMF.uniformOfFintype (Grid p T)).toMeasure, inferInstance⟩ :
    ProbabilityMeasure (Grid p T)) (draw p T)

def law (p : Params) (T : ℕ) : ProbabilityMeasure (Seed p) :=
  if 1/Real.sqrt p.ε ≤ (p.n : ℝ) then
    ⟨Measure.dirac (positive (LogisticTargetLoss.lowStep p.toParams), 0), inferInstance⟩
  else gridLaw p T

def algorithm (p : Params) (T : ℕ) := gd p (law p T)

end

end LongTails.Algorithms.RandomStartLogistic
