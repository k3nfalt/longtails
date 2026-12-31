import LongTails.Setups.PrivateStochasticConvex
import LongTails.Proofs.PrivateLaplaceMechanism

open MeasureTheory

namespace OracleTemplate.PrivateLaplaceOutput

open LongTails.Setups.PrivateStochasticConvex
open OracleTemplate.PrivateLaplaceMechanism

noncomputable def noiseLaw (p : Params) : ProbabilityMeasure ℝ :=
  if h : 0 < scale p then ⟨laplace (scale p), isProbabilityMeasure_laplace h⟩
  else ⟨Measure.dirac 0, inferInstance⟩

lemma noiseLaw_of_pos {p : Params} (h : 0 < scale p) :
    (noiseLaw p : Measure ℝ) = laplace (scale p) := by
  simp [noiseLaw, h]

noncomputable def algorithm (p : Params) : Algorithm ℝ ℝ ℝ 1 where
  Seed := ℝ
  law := noiseLaw p
  State := ℝ × ℝ
  initial z := (0, z)
  query _ := (0, 0)
  update s r := (r, s.2)
  output s := -(s.1) + s.2

end OracleTemplate.PrivateLaplaceOutput
