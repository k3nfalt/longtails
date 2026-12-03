import LongTails.Setups.FlatPreferenceConvex

namespace LongTails.Setups.FlatPreferenceConvexHard

abbrev spec : OracleTemplate.Setup :=
  { FlatPreferenceConvex.spec with
    valid := fun p => FlatPreferenceConvex.spec.valid p ∧ 2 * p.ε ≤ p.G ∧
      p.c * (4 * p.ε) ^ (p.k + 1) ≤ 1/2 ∧ p.δ ≤ 1/4 }

end LongTails.Setups.FlatPreferenceConvexHard
