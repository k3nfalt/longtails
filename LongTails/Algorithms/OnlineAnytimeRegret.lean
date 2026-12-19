import LongTails.Setups.OnlineAnytimeRegret
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OracleTemplate.OnlineAnytimeRegret

open LongTails.Setups.OnlineAnytimeRegret

noncomputable def stepSize (p : Public) (t : ℕ) : ℝ :=
  p.D / (p.G * Real.sqrt (((t + 1 : ℕ) : ℝ)))

noncomputable def project (p : Public) (z : EuclideanSpace ℝ (Fin p.d)) : p.K := by
  classical
  exact if h : IsCompact p.K ∧ Convex ℝ p.K then
    let hmin := exists_norm_eq_iInf_of_complete_convex ⟨p.x0.val, p.x0.property⟩
      h.1.isComplete h.2 z
    ⟨hmin.choose, hmin.choose_spec.1⟩
  else p.x0

noncomputable def trajectory (p : Public) (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ) : ℕ → p.K
  | 0 => p.x0
  | t + 1 => project p ((trajectory p losses t).val -
      stepSize p t • gradient (losses t) (trajectory p losses t))

noncomputable def algorithm (p : Public) : Algorithm p.K (EuclideanSpace ℝ (Fin p.d)) Unit where
  State := ℕ × p.K
  initial _ := (0, p.x0)
  query s := (0, s.2)
  update s g := (s.1 + 1, project p (s.2.val - stepSize p s.1 • g))
  output _ := ()

end OracleTemplate.OnlineAnytimeRegret
