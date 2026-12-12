import LongTails.Setups.CorruptedSharpConvex
import LongTails.Setups.HighDimensionalSharpLipschitzConvex

namespace LongTails.Setups.HighDimensionalCorruptedSharpConvex

open OracleTemplate

abbrev spec : Setup := { CorruptedSharpConvex.spec with
  valid := fun p => HighDimensionalSharpLipschitzConvex.spec.valid p.toParams }

end LongTails.Setups.HighDimensionalCorruptedSharpConvex
