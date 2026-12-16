import LongTails.Setups.OnlineLongTermConstraint

namespace OracleTemplate.OnlineLongTermConstraint

open LongTails.Setups.OnlineLongTermConstraint

noncomputable def algorithm (p : Public) :
    Algorithm p.K (EuclideanSpace ℝ (Fin p.d) × EuclideanSpace ℝ (Fin p.d) × ℝ) Unit where
  State := Unit
  initial _ := ()
  query _ := (0, p.x0)
  update _ _ := ()
  output _ := ()

end OracleTemplate.OnlineLongTermConstraint
