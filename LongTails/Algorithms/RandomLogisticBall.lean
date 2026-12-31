import LongTails.Algorithms.JointLogistic

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory
open LongTails.Algorithms.JointLogistic (positive)

namespace LongTails.Algorithms.RandomLogisticBall

noncomputable section

def horizon (p : Params) : ℕ := ⌈3*(p.n:ℝ)*(p.R/p.γ)^2⌉₊

def width (p : Params) (δ : ℝ) : ℝ :=
  δ*(p.γ/p.R)/(4*Real.sqrt (p.d:ℕ)*p.n*(horizon p+1)^(p.n:ℕ))

def scale (p : Params) (δ : ℝ) : ℝ :=
  let τ := width p δ
  Real.log (max (p.n*horizon p/τ) (1/p.ε))/τ

def ball (p : Params) : ProbabilityMeasure (Point p) :=
  ⟨ProbabilityTheory.cond volume (Metric.closedBall 0 1),
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (Metric.measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne⟩

def zeroStep (p : Params) : ℝ :=
  if Real.log 2 - p.ε ≤ 1/32 then 1/(8*p.R^2) else 2*Real.log (2/p.ε)/p.R^2

def draw (p : Params) (δ : ℝ) (y : Point p) : Seed p :=
  let Q := scale p δ
  (positive (p.n*Q/p.R^2), (Q/p.R) • y)

def law (p : Params) (δ : ℝ) : ProbabilityMeasure (Seed p) :=
  if Real.log (2/p.ε)/p.ε < p.n then
    ⟨Measure.dirac (positive (zeroStep p), 0), inferInstance⟩
  else ProbabilityMeasure.map (ball p) (draw p δ)

def algorithm (p : Params) (δ : ℝ) := gd p (law p δ)

end

end LongTails.Algorithms.RandomLogisticBall
