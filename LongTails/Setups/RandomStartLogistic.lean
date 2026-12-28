import LongTails.Setups.MeanLogistic

open MeasureTheory OracleTemplate

namespace LongTails.Setups.RandomStartLogistic

noncomputable def spec : Setup := { MeanLogistic.spec with
  successful := fun p x out P =>
    (P : Measure _) {ω | p.ε < MeanLogistic.loss x.val (out ω)} < ENNReal.ofReal p.δ }

end LongTails.Setups.RandomStartLogistic
