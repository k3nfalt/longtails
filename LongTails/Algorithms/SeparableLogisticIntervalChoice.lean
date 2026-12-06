import LongTails.Algorithms.SeparableLogisticThreeRowRate

namespace LongTails.Algorithms.SeparableLogisticIntervalChoice

open LongTails.Setups.SeparableLogisticLossGD
open scoped Classical
noncomputable section

def level (m M : ℝ) : ℕ := Nat.log2 ⌊M/m⌋₊

def limit (n:ℕ)(g m:ℝ):ℕ:=
  let U:=2*(n:ℝ)/g^2
  ⌈2*U⌉₊+(n+level m U).choose n*(n+64*⌈10/g^2⌉₊).choose n+1

def stepScale (n:ℕ)(g m:ℝ):ℝ:=
  max (LongTails.Algorithms.SeparableLogisticLossGD.scale g m n (limit n g m)) ((n:ℝ)/m^2)

def cap (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  let n : ℕ := p.n
  let J := ⌈Real.log (16*c*max (n:ℝ) (1/p.ε))/Real.log 2⌉₊
  ⌈16*(n:ℝ)*c⌉₊+(n+J).choose n*(n+⌈2700*c⌉₊).choose n+1

def stepSize (p : Params) : ℝ :=
  let g := p.γ/(2*p.R)
  let m := min (1/2) ((p.n:ℝ)*p.ε/2)
  stepScale p.n g m*(p.n:ℝ)/p.R^2

def previous (p : Params) : ℕ :=
  if SeparableLogisticThreeRowRate.take p then SeparableLogisticThreeRowRate.proposed p
  else SeparableLogisticThreeRowRate.oldCount p

def chosen (p : Params) : ℝ :=
  if cap p < previous p then stepSize p else SeparableLogisticThreeRowRate.chosen p

def algorithm (p : Params) := gd p (chosen p)

end
end LongTails.Algorithms.SeparableLogisticIntervalChoice
