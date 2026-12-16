import LongTails.Setups.SubmodularMaximization

namespace OracleTemplate.SubmodularMaximization

open LongTails.Setups.SubmodularMaximization

noncomputable def ones (d : ℕ) : Point d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ => (1 : ℝ))

noncomputable def lmo {d : ℕ} (g : Point d) : Point d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => if 0 ≤ coord i g then (1 : ℝ) else 0)

noncomputable def frankWolfe (d : ℕ) :
    Algorithm (Point d) (Point d) (Point d) 1 where
  Seed := Unit
  State := Point d × ℕ
  initial _ := (0, 0)
  query s := (0, s.1)
  update s g := (s.1 + (1 / ((s.2 : ℝ) + 2)) • (lmo g - s.1), s.2 + 1)
  output s := s.1

end OracleTemplate.SubmodularMaximization
