import LongTails.Algorithms.FractionalKernel
import LongTails.Setups.RelativeMonotoneEquations

noncomputable section

open OracleTemplate LongTails.Setups.RelativeMonotoneEquations

namespace LongTails.Algorithms.Fractional

variable {P : Params} {n : ℕ}

abbrev Transcript (P : Params) (n : ℕ) := Fin n → Point P × Point P

def shifted (η : ℝ) (s : Transcript P n) (i : Fin n) : Point P :=
  (s i).1 - η • (s i).2

def past (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (s : Transcript P n) (i : Fin n) :=
  ∑ j : Fin n, if j < i then A i j • (weight A j • shifted η s j) else 0

def point (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (s : Transcript P n) (i : Fin n) :=
  -(weight A i)⁻¹ • past A η s i

def rescale (α : ℝ) (r : Point P) := (1 - α ^ 2)⁻¹ • r

def output (s : Transcript P n) : Point P :=
  if hn : 0 < n then
    let i := Classical.choose (Finset.univ.exists_min_image (fun i => ‖(s i).2‖)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (s i).1
  else 0

def algorithm (P : Params) (n : ℕ) (p η : ℝ) : Algorithm (Point P) (Point P) (Point P) where
  State := ℕ × Transcript P n
  initial _ := (0, 0)
  query s := (0, if h : s.1 < n then point (triangle p n) η s.2 ⟨s.1, h⟩ else 0)
  update s r :=
    if h : s.1 < n then
      let i : Fin n := ⟨s.1, h⟩
      (s.1 + 1, Function.update s.2 i (point (triangle p n) η s.2 i, rescale P.α r))
    else s
  output s := output s.2

end LongTails.Algorithms.Fractional
