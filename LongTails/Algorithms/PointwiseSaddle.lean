import LongTails.Setups.PointwiseSaddle
import LongTails.Algorithms.PointwiseHessianModelFlow

namespace LongTails.Algorithms.PointwiseSaddle

open OracleTemplate LongTails.Setups.PointwiseSaddle
open scoped RealInnerProductSpace
open Classical

noncomputable section

def scale (p : Params) : ℝ := p.L₀ / p.δ + Real.sqrt p.L₁

def tolerance (p : Params) : ℝ := min p.ε (p.δ / scale p)

def radius (p : Params) : ℝ := 1 / (64 * scale p)

abbrev flow (p : Params) : LongTails.Setups.PointwiseHessianStationarity.Params :=
  ⟨p.d, p.L₀, p.L₁, p.Δ, 0, tolerance p⟩

def escape (p : Params) (g : Point p) (H : Point p →L[ℝ] Point p) (s : Point p) : Prop :=
  ‖s‖ = radius p ∧ ⟪g, s⟫ ≤ 0 ∧ ∃ a : ℝ, p.δ < a ∧ H s = (-a) • s

def step (p : Params) (x g : Point p) (H : Point p →L[ℝ] Point p) : Point p :=
  if ‖g‖ ≤ tolerance p then
    if h : ∃ s, escape p g H s then x + h.choose else x
  else
    let t := PointwiseHessianModelFlow.stopTime (flow p) g H
    x + PointwiseHessianModelFlow.displacement (p := flow p) g H t

def algorithm (p : Params) : Algorithm (Point p) (Reply p) (Point p) where
  State := Point p
  initial _ := 0
  query x := (0, x)
  update x r := step p x r.2.1 r.2.2
  output x := x

end
end LongTails.Algorithms.PointwiseSaddle
