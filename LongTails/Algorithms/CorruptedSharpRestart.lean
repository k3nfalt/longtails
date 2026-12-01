import LongTails.Setups.CorruptedSharpConvex
import LongTails.Algorithms.ComponentEnvelope
import LongTails.Algorithms.Clipping
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OracleTemplate OracleTemplate.ComponentEnvelope
open LongTails.Setups.CorruptedSharpConvex
open scoped RealInnerProductSpace

namespace LongTails.Algorithms.CorruptedSharpRestart

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def batch (p : Params) : ℕ := ⌈64 * p.L / p.μ⌉₊

def phases (p : Params) : ℕ :=
  ⌈20 * Real.log (1 + p.μ * p.D / p.ε) + 40 * p.k / (p.L / p.μ)⌉₊

def project (c : E) (r : ℝ) (x : E) : E := c + clip r (x - c)

def train (G r : ℝ) (m : ℕ) (c : E) : ℕ → E → E → Program E E E
  | 0, _, total => .done ((m : ℝ)⁻¹ ^ 2 • total)
  | n + 1, x, total => .ask x fun v =>
      train G r m c n (project c r (x - (r / (G * m)) • clip G v)) (total + x)

def trial (G r : ℝ) (m : ℕ) (c : E) := train G r m c (m ^ 2) c 0

def node (c y : E) (n i : ℕ) : E := c + ((i : ℝ) / n) • (y - c)

def chord (G : ℝ) (c y : E) (n : ℕ) : ℕ → Program E E ℝ
  | 0 => .done 0
  | i + 1 => .ask (node c y n i) fun v =>
      (chord G c y n i).map fun t => t + ⟪clip G v, y - c⟫ / n

def search (p : Params) : ℕ → Space p.d → ℝ → Program (Space p.d) (Space p.d) (Space p.d)
  | 0, c, _ => .done c
  | j + 1, c, r => (trial p.L r (batch p) c).bind fun y =>
      (chord p.L c y ((batch p)^2) ((batch p)^2)).bind fun change =>
        if change ≤ -(p.μ * r) / 4 then search p j y (2 * r)
        else search p j c (r / 2)

def plan (p : Params) :=
  (trial p.L p.D (batch p) p.x0).bind fun y => search p (phases p) y p.D

def output (p : Params) (s : Program (Space p.d) (Space p.d) (Space p.d)) := s.output p.x0

def algorithm (p : Params) : Algorithm (Space p.d) (Space p.d) (Space p.d) where
  State := Program (Space p.d) (Space p.d) (Space p.d)
  initial _ := plan p
  query s := (0, s.query p.x0)
  update := Program.update
  output := output p

end

end LongTails.Algorithms.CorruptedSharpRestart
