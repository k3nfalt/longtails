import LongTails.Template
import Mathlib.Basic.Real.Basic

namespace LongTails.Algorithms.ScalarRegularizedGaussNewton

open OracleTemplate

noncomputable def method (regularization : ℕ → ℝ → ℝ × ℝ → ℝ) :
    Algorithm ℝ (ℝ × ℝ) ℝ where
  State := ℕ × ℝ
  initial _ := (0, 0)
  query s := (0, s.2)
  update s r := (s.1 + 1, s.2 - r.2 * r.1 / (r.2 ^ 2 + regularization s.1 s.2 r))
  output s := s.2

end LongTails.Algorithms.ScalarRegularizedGaussNewton
