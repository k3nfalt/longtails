import LongTails.Setups.BrightnessFrozenReadout

open OracleTemplate

namespace LongTails.Algorithms.BrightnessFrozenReadout

open LongTails.Setups
open ManySampleConvolutionalPerceptron (Space)

def output {d : ℕ} (θ : Space d) := θ

noncomputable def algorithm (p : BrightnessScaledTwoTap.Params) (η : ℝ) :
    Algorithm (Space p.d) (BrightnessScaledTwoTap.Reply p.d) (Space p.d) where
  State := Space p.d
  initial _ := BrightnessScaledTwoTap.start p
  query θ := (0,θ)
  update θ r := BrightnessFrozenReadout.update θ η r
  output := output

end LongTails.Algorithms.BrightnessFrozenReadout
