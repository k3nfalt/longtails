import LongTails.Algorithms.SeparableLogisticFourContactChoice
import LongTails.Algorithms.SeparableLogisticUniformRates
import LongTails.Algorithms.SeparableLogisticFourthCriticalRate

import LongTails.Algorithms.SeparableLogisticSingleHelperRate
import LongTails.Algorithms.SeparableLogisticGroupRate
import LongTails.Algorithms.SeparableLogisticFifthPulseRate
import LongTails.Algorithms.SeparableLogisticFourthPulseRate

namespace LongTails.Algorithms.SeparableLogisticPrecisionRates

open LongTails.Setups.SeparableLogisticLossGD
open scoped Classical

namespace Few

noncomputable def scale (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let κ:ℝ:=1/65536
  let θ:=κ*m/(8*n)
  max (2*10^6*n/m) (max (2^20/θ) (4/(θ*κ*m)))

end Few

namespace Moderate

noncomputable def count (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  let m:=min (1/2) (n*p.ε/2)
  let Z:=8*n/m
  let e:=1000*max 0 ((p.R/p.γ)^2-C)+1/(10^6*Z)
  32784*(p.n:ℕ)+⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+9

noncomputable def scale (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let Z:=8*n/m
  let τ:=m/(10^9*Z)
  let κ:=min τ (1/(1000*n))
  let θ:=min (κ*m/(8*n)) (τ/(4*n*((count p:ℝ)+1)))
  max (200*n/m) (max (2048/θ) (max (4/(θ*κ*m)) (4/(θ*τ))))

end Moderate

namespace Sparse

noncomputable def count (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  let n := (p.n:ℝ)
  let Z := 16*c*max n (1/p.ε)
  let d := c-3+1/Z
  let K := ⌊Real.log Z/Real.log (1+1/(128*d))⌋₊+1
  ⌈16*n*c⌉₊+6*(K+6)+2

noncomputable def rate (p : Params) : ℝ :=
  let c := (p.R/p.γ)^2
  let n := (p.n:ℝ)
  let d := c-3+1/(16*c*max n (1/p.ε))
  let e := min (1/128) d
  let m := min (1/2) (n*p.ε/2)
  let θ := e*m/(n*(count p))
  let B := max (2/m) (1/(θ*e*m))
  B*n/p.R^2

end Sparse

namespace Transition

noncomputable def rate (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  if n*((p.R/p.γ)^2-C)≤1/10000 then Moderate.scale p*n/p.R^2
  else Sparse.rate p

end Transition

namespace First

noncomputable def rate (p : Params) : ℝ :=
  if (p.n:ℕ)≤13 then Few.scale p*(p.n:ℝ)/p.R^2
  else Transition.rate p

end First

def firstRange (p : Params) : Prop :=
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  4≤(p.n:ℕ) ∧ 3≤c ∧ c≤16/5 ∧ n*p.ε<Real.log 2

def nextRange (p : Params) : Prop :=
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let C₃ := 3+n^2/((n-3)^2-3)
  10^6≤n ∧ 16/5≤c ∧ c≤C₃+min (1/(100*n)) (n*p.ε/2^22) ∧ n*p.ε<Real.log 2

def polynomialRange (p : Params) : Prop :=
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  10^6≤n ∧ 16/5≤c ∧ c≤5 ∧ n*p.ε<Real.log 2

def cubicRange (p : Params) : Prop :=
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  10^6≤n ∧ 5≤c ∧ c≤6 ∧ n*p.ε<Real.log 2

def groupRange (p : Params) : Prop :=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let k:=⌊c⌋₊-1
  6<c ∧ 2^30*(k:ℝ)^4≤n ∧ n*p.ε<Real.log 2

def centeredRange (p : Params) : Prop :=
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let q := max 2 (3-4/c)+1/100
  4≤(p.n:ℕ) ∧ (p.n:ℕ)≤21 ∧
    c≤max (3+8/(2*n-3)) (1+(99/25+2*n*q-(n-2)^2)/q^2)

def fourRange (p : Params) : Prop := (p.n:ℕ)=4 ∧ 8≤(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤10

def singleRange (p : Params) : Prop := (p.n:ℕ)=4 ∧ (p.R/p.γ)^2<9

noncomputable def target (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let L:=Real.log (2/p.ε)
  let C:=2+n^2/((n-2)^2-2)
  if centeredRange p then 2^24*(p.n:ℕ)+4
  else if firstRange p then ⌈2^33*(n+L/Real.log (4/max p.ε (c-C)))⌉₊
  else if nextRange p then ⌈64*(n+L)⌉₊
  else if polynomialRange p then
    let C₃ := 3+n^2/((n-3)^2-3)
    ⌈2^19*(n+L+(L/Real.log (4/max p.ε (c-C₃)))^2)⌉₊
  else if cubicRange p then
    let C₄ := 4+n^2/((n-4)^2-4)
    ⌈2^38*(n+L^2+(L/Real.log (4/max p.ε (c-C₄)))^3)⌉₊
  else if groupRange p then
    let k:=⌊c⌋₊-1
    let C:=(k:ℝ)+n^2/((n-k)^2-k)
    let X:=L/Real.log (4/max p.ε (c-C))
    ⌈16*c*n+(2^25*L)^(k-2)+(2^25*X)^(k-1)⌉₊
  else if fourRange p then SeparableLogisticFourContactChoice.limit p
  else if singleRange p then ⌈2^44*L/(9-c)⌉₊
  else SeparableLogisticUniformRates.horizon p

noncomputable def rate (p : Params) : ℝ :=
  if SeparableLogisticUniformRates.horizon p≤target p then SeparableLogisticUniformRates.uniformRate p
  else if centeredRange p then Few.scale p*(p.n:ℝ)/p.R^2
  else if firstRange p then First.rate p
  else if nextRange p then SeparableLogisticFourthCriticalRate.rate p
  else if polynomialRange p then SeparableLogisticFourthPulseRate.combined p
  else if cubicRange p then SeparableLogisticFifthPulseRate.combined p
  else if groupRange p then SeparableLogisticGroupRate.combined p ((⌊(p.R/p.γ)^2⌋₊-1)-2)
  else if fourRange p then SeparableLogisticFourContactChoice.rate p
  else SeparableLogisticSingleHelperRate.rate p

noncomputable def algorithm (p : Params) := gd p (rate p)

end LongTails.Algorithms.SeparableLogisticPrecisionRates
