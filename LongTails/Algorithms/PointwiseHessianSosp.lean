import LongTails.Setups.PointwiseHessianSosp
import LongTails.Algorithms.PointwiseHessianModelFlow

namespace LongTails.Algorithms.PointwiseHessianSosp

open OracleTemplate LongTails.Setups.PointwiseHessianSosp
open scoped RealInnerProductSpace
open Classical

noncomputable section

def scale (p : Params) : ℝ := p.L₀ + Real.sqrt p.L₁ * p.δ

def tolerance (p : Params) : ℝ := min p.ε (p.δ ^ 2 / scale p)

def flow (p : Params) : LongTails.Setups.PointwiseHessianStationarity.Params :=
  ⟨p.d, p.L₀, p.L₁, p.Δ, 0, tolerance p⟩

def radius (p : Params) : ℝ := p.δ / (1000 * scale p)

def certificate (p : Params) (g : Point p) (H : Point p →L[ℝ] Point p) (s : Point p) (μ : ℝ) : Prop :=
  ‖s‖ ≤ radius p ∧ 0 ≤ μ ∧
    g + H s + (200 * scale p * ‖s‖ + μ) • s = 0 ∧
    μ * (‖s‖ - radius p) = 0 ∧
    ∀ v, 0 ≤ ⟪v, H v + (200 * scale p * ‖s‖ + μ) • v⟫

def escape (p : Params) (g : Point p) (H : Point p →L[ℝ] Point p) : Point p :=
  if h : ∃ s, ∃ μ, certificate p g H s μ then h.choose else 0

def step (p : Params) (x g : Point p) (H : Point p →L[ℝ] Point p) : Point p :=
  if ‖g‖ ≤ tolerance p then
    if defect (p := p) H ≤ p.δ then x else x + escape p g H
  else
    PointwiseHessianModelFlow.output (PointwiseHessianModelFlow.step (flow p) x g H)

def output (p : Params) (x : Point p) : Point p := x

def algorithm (p : Params) : Algorithm (Point p) (Reply p) (Point p) where
  State := Point p
  initial _ := 0
  query x := (0, x)
  update x r := step p x r.2.1 r.2.2
  output := output p

end

end LongTails.Algorithms.PointwiseHessianSosp
