import LongTails.Algorithms.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticFixedSample

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def three (γ m U : ℝ) : ℝ :=
  2*(48*(1/γ^2))*(4+20*Real.log (1/(γ*m/4)))*(Real.log (1+1/γ^2*U/(γ*m/4))+1)+
    (4+8*(1/γ^2)*Real.log (1/(γ*m/4)))

noncomputable def count (g m n : ℝ) (d : ℕ) : ℕ :=
  let U := 2*n/g^2
  let K := ⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1
  let J := ⌊Real.log (U/max (n/2) (U*m))/Real.log (1+g^2/2)⌋₊+1
  let L := ⌊three g m U⌋₊+2
  ⌈U⌉₊+1+J*(2*d*(L*(K+1)^(d-4)))

noncomputable def scale (g m n : ℝ) (T : ℕ) : ℝ :=
  let U := 2*n/g^2
  let θ := min (g^3*m/(160*n*T)) (g^2*m^2/(4*U*n*T))
  max (2/m) (32/(θ*g^4*m))

noncomputable def rate (p : Params) : ℝ :=
  let m := min (1/2) ((p.n:ℝ)*p.ε/2)
  let g := p.γ/(2*p.R)
  if 4≤(p.n:ℕ) then scale g m p.n (count g m p.n p.n)*(p.n:ℝ)/p.R^2
  else SeparableLogisticLossGD.scale g m p.n (SeparableLogisticLossGD.count g m p.n p.n)*(p.n:ℝ)/p.R^2

noncomputable def algorithm (p : Params) := gd p (rate p)

end LongTails.Algorithms.SeparableLogisticFixedSample
