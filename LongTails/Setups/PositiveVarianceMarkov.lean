import LongTails.Setups.MarkovSmoothNonconvex

namespace LongTails.Setups.PositiveVarianceMarkov

open MarkovSmoothNonconvex

def Valid (p : Params) : Prop :=
  0 < p.L ∧ 0 < p.ε ∧ 1 ≤ p.τ ∧ 0 < p.σ ∧ 0 < p.Δ

abbrev spec : OracleTemplate.Setup := { MarkovSmoothNonconvex.spec with valid := Valid }

end LongTails.Setups.PositiveVarianceMarkov
