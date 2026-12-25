import LongTails.Setups.RelativeSharp

namespace LongTails.Algorithms.RelativeSharp

open OracleTemplate LongTails.Setups.RelativeSharp

noncomputable def method (p : Params) :
    Algorithm (EuclideanSpace ℝ (Fin p.d)) (EuclideanSpace ℝ (Fin p.d))
      (EuclideanSpace ℝ (Fin p.d)) where
  State := EuclideanSpace ℝ (Fin p.d) × ℝ
  initial _ := (p.x0, p.D)
  query s := (0, s.1)
  update s g :=
    let β := p.μ / p.L - p.α
    (s.1 - (β * s.2 / (4 * p.L)) • g, (1 - β ^ 2 / 8) * s.2)
  output := Prod.fst

end LongTails.Algorithms.RelativeSharp
