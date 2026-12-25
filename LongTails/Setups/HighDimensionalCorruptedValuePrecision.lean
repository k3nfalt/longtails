import LongTails.Setups.CorruptedValuePrecision
import LongTails.Setups.HighDimensionalCorruptedFirstOrderNonconvex

open OracleTemplate

namespace LongTails.Setups.HighDimensionalCorruptedValuePrecision

abbrev spec : Setup := { CorruptedValuePrecision.spec with
  valid := fun (p : CorruptedValuePrecision.Params) =>
    HighDimensionalCorruptedFirstOrderNonconvex.spec.valid p.toParams ∧ 0 ≤ p.η }

end LongTails.Setups.HighDimensionalCorruptedValuePrecision
