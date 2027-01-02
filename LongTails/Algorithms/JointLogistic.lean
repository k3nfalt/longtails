import LongTails.Setups.SeparableLogisticLossGDExpectation
import LongTails.Algorithms.LogisticTargetLoss
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.ConditionalProbability

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory Module

namespace LongTails.Algorithms.JointLogistic

noncomputable section

open scoped ENNReal

def vol (p : Params) : Measure (Point p) := μH[finrank ℝ (Point p)]

instance (p : Params) : (vol p).IsAddHaarMeasure := by unfold vol; infer_instance

def H (p : Params) := 4 / p.ε
def reach (p : Params) (T : ℕ) := (1 + (T:ℝ)*p.n)*p.R
def extra (p : Params) := 4 + (8 + 4*H p)/p.γ
def ratio (p : Params) (T : ℕ) := ((reach p T + extra p)/p.R)^(p.d:ℕ)
def cap (p : Params) (T : ℕ) := 2 + reach p T * p.R
def goal (p : Params) (δ : ℝ) (T : ℕ) := p.ε*δ / (16*cap p T*ratio p T)

def radius (p : Params) (K : ℕ) := (min (p.γ/2) 1 / (100*K))^2
def width (p : Params) (K : ℕ) := radius p K / p.n
def errors (p : Params) : ℝ := (p.n:ℝ)^2 + 2*2^(p.n:ℕ)

def factor (p : Params) (K : ℕ) :=
  let d := width p K
  let A := 4*((⌊2/d⌋₊ : ℝ)+1)
  (p.n:ℝ)*A^(p.n:ℕ)*((1+2*p.R)/radius p K)^(p.d:ℕ)

def single (p : Params) : ℕ → ℝ
  | 0 => 0
  | j+1 => p.n + errors p + factor p 1 * single p j

def parts (p : Params) (τ : ℝ) := ⌈4*errors p/τ⌉₊ + 1

def gain (p : Params) (j : ℕ) (τ : ℝ) :=
  4 * factor p (parts p τ) * single p j / (τ * (p.γ/2)^2)

def ready (p : Params) (m K : ℕ) (J : ℝ) : Prop :=
  let q := (m:ℝ)^8
  let d := width p K
  K ≤ m ∧ 16 ≤ d*(q*(p.γ/2)^2) ∧ 1 ≤ d*m^2 ∧
    10^10*p.R^2 ≤ d*m^2 ∧ J^2 ≤ q*Real.exp (-H p)/4

def schedule (p : Params) (m : ℕ) : ℕ → ℝ → Prop
  | 0, _ => True
  | j+1, τ =>
    let K := parts p τ
    ready p m K (gain p j τ) ∧ schedule p m j (τ / (4 * factor p K))

def fits (p : Params) (δ : ℝ) (T m : ℕ) : Prop :=
  ready p m 1 0 ∧ schedule p m T (goal p δ T) ∧
  8 ≤ (m:ℝ)^8 * p.R^2 ∧ 8 * single p T * ratio p T ≤ (m:ℝ)^8

def index (p : Params) (δ : ℝ) (T : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, fits p δ T m then Nat.find h else 1

def scale (p : Params) (δ : ℝ) (T : ℕ) := (index p δ T : ℝ)^8

def positive (η : ℝ) : Set.Ioi (0 : ℝ) :=
  if h : 0 < η then ⟨η,h⟩ else ⟨1,(zero_lt_one : (0:ℝ) < 1)⟩

def region (p : Params) (q : ℝ) := Metric.closedBall (0 : Point p) (q*p.R)

def uniform (p : Params) (q : ℝ) : ProbabilityMeasure (Point p) := by
  classical
  exact if h : vol p (region p q) ≠ 0 then
    ⟨ProbabilityTheory.cond (vol p) (region p q),
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite h
        (measure_closedBall_lt_top.ne)⟩
  else ⟨Measure.dirac 0, inferInstance⟩

def draw (p : Params) (q : ℝ) (w : Point p) : Seed p := (positive (p.n*q),w)

def zeroStartParams (p : Params) : LongTails.Proofs.SeparableLogisticSquare.Params :=
  ⟨p.n, p.ε, p.γ, p.R⟩

def law (p : Params) (δ : ℝ) (T : ℕ) : ProbabilityMeasure (Seed p) :=
  if 1/Real.sqrt p.ε ≤ (p.n:ℝ) then
    ⟨Measure.dirac (positive (LogisticTargetLoss.lowStep (zeroStartParams p)), 0), inferInstance⟩
  else
    let q := scale p δ T
    ProbabilityMeasure.map (uniform p q) (draw p q)

def algorithm (p : Params) (δ : ℝ) (T : ℕ) := gd p (law p δ T)

end

end LongTails.Algorithms.JointLogistic
