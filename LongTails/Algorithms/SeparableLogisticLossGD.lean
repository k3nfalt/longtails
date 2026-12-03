import LongTails.Setups.SeparableLogisticLossGD

open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticLossGD

noncomputable def standardRate (p : Params) : ℝ :=
  if Real.log 2 ≤ p.ε then 1
  else if max (p.n : ℝ) (1/Real.sqrt p.ε) ≤ Real.log (2/p.ε)/p.ε then
    max (p.n : ℝ) (1/Real.sqrt p.ε)/p.R^2
  else 2*Real.log (2/p.ε)/p.R^2

noncomputable def count (g m n : ℝ) (d : ℕ) : ℕ :=
  let U := 2*n/g^2
  let b := min (1/2) (g^2*n/4)
  let K := ⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1
  let J := ⌊U/b⌋₊+1
  1+J*(2*(K+1)^(d-2))

noncomputable def scale (g m n : ℝ) (T : ℕ) : ℝ :=
  let U := 2*n/g^2
  let θ := min (g^2*m/(8*n)) (g^2*m^2/(4*U*n*T))
  max (2/m) (4/(θ*g^2*m))

noncomputable def sparseCount (C n ε : ℝ) : ℕ :=
  let K := ⌊Real.log (4*C*max n (1/ε))/Real.log (1+1/(64*C))⌋₊+2
  ⌈4*n*C⌉₊+K^(⌊2*C⌋₊+1)+1

noncomputable def sparseScale (C m n : ℝ) (T : ℕ) :=
  let θ := m/(8*(1+C)*n*T)
  max (2/m) (64*C/(m*θ))

noncomputable def criticalScale (n ε : ℝ) (T : ℕ) : ℝ :=
  let a := min (ε/100) (1/(1000*n*((T : ℝ)+1)))
  1024*(1/a+1/ε^2)

noncomputable def rate (p : Params) : ℝ :=
  let m := min (1/2) ((p.n : ℝ)*p.ε/2)
  let g := p.γ/(2*p.R)
  let T := count g m p.n p.n
  if Real.log 2 ≤ p.ε then 1
  else if p.R^2 ≤ 2*p.γ^2 then 2*(p.n : ℝ)*Real.log (1/p.ε)/p.γ^2
  else if Real.log 2-p.ε ≤ 1/32 then 1/(8*p.R^2)
  else if 7*p.R ≤ 10*p.γ then
    let β := 1-2*(p.γ/p.R)^2
    let d := max 1 (β*Real.log (2/p.ε))
    if (p.n : ℝ) ≤ d/p.ε then
      criticalScale p.n p.ε (⌈4*(p.n : ℝ)*β⌉₊+4)/p.R^2
    else 2^14*d/β/p.R^2
  else if sparseCount (4*(p.R/p.γ)^2) p.n p.ε ≤
      min T ⌈2144*(p.R/p.γ)^2 * min (max (p.n : ℝ) (1/Real.sqrt p.ε)) (Real.log (2/p.ε)/p.ε)⌉₊ then
    let C := 4*(p.R/p.γ)^2
    sparseScale C m p.n (sparseCount C p.n p.ε)*(p.n : ℝ)/p.R^2
  else if T ≤ ⌈2144*(p.R/p.γ)^2 * min (max (p.n : ℝ) (1/Real.sqrt p.ε)) (Real.log (2/p.ε)/p.ε)⌉₊ then
    scale g m p.n T*(p.n : ℝ)/p.R^2
  else standardRate p

noncomputable def algorithm (p : Params) := gd p (rate p)

end LongTails.Algorithms.SeparableLogisticLossGD
