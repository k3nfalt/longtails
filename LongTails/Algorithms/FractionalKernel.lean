import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Matrix.Order

noncomputable section

open Matrix
open scoped MatrixOrder

namespace LongTails.Algorithms.Fractional

def coeff (p : ℝ) (k : ℕ) := Ring.choose p k * (-1) ^ k

def triangle (p : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j.val ≤ i.val then coeff p (i.val - j.val) else 0

def modulus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) := CFC.sqrt (Aᵀ * A)

def weight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) := (modulus A)⁻¹ *ᵥ 1

end LongTails.Algorithms.Fractional
