import LongTails.Setups.CoarseValueStationarity
import LongTails.Setups.HighDimensionalCorruptedFirstOrderNonconvex

open OracleTemplate

namespace LongTails.Setups.HighDimensionalCoarseValueStationarity

abbrev spec : Setup := { CoarseValueStationarity.spec with
  valid := fun p => 0 ≤ p.η ∧
    HighDimensionalCorruptedFirstOrderNonconvex.spec.valid p.toParams }

end LongTails.Setups.HighDimensionalCoarseValueStationarity
