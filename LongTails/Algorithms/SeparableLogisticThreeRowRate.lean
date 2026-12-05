import LongTails.Algorithms.SeparableLogisticContactStep

namespace LongTails.Algorithms.SeparableLogisticThreeRowRate

open LongTails.Setups.SeparableLogisticLossGD
noncomputable section

def C (g:ℝ):ℝ:=1/g^2
def mu (g m:ℝ):ℝ:=g*m/2
def cap (g n:ℝ):ℝ:=2*n/g^2
def dust (g m n T:ℝ):ℝ:=g^4*m^2/(16384*n^2*T)
def scale (g m θ:ℝ):ℝ:=16384/(g^4*m*θ)
def A (g m n:ℝ):ℝ:=32*n/(g^6*m)
def L (g m n:ℝ):ℝ:=1+Real.log (A g m n)
def k (g m n:ℝ):ℕ:=⌈512*(C g)*(L g m n)⌉₊
def J (g m n:ℝ):ℕ:=⌈2*L g m n⌉₊
def K (g m n:ℝ):ℕ:=⌈4*C g*L g m n⌉₊
def blocks (g n:ℝ):ℕ:=⌈8*C g*(n+Real.log (4*C g))⌉₊
def leaf (g m n:ℝ):ℕ:=1+J g m n*(2*k g m n)
def steps (g m:ℝ) (n:ℕ):ℕ:=1+blocks g n*((K g m n+1)^(n-4)*leaf g m n)

def proposed (p:Params):ℕ:=
  let c:=(p.R/p.γ)^2
  let l:=1+Real.log (8192*(p.n:ℝ)*c^3/p.ε)
  ⌈2^20*c^2*((p.n:ℝ)+Real.log (16*c))*l^2⌉₊*(1+⌈16*c*l⌉₊)^((p.n:ℕ)-4)
def oldCount (p:Params):ℕ:=
  min (min (LongTails.Algorithms.SeparableLogisticUniformRates.horizon p)
      (LongTails.Algorithms.SeparableLogisticPrecisionRates.target p))
    (LongTails.Algorithms.SeparableLogisticContactStep.count p)
def take (p:Params):Prop:=4≤(p.n:ℕ) ∧ proposed p<oldCount p
def stepSize (p:Params):ℝ:=
  let g:=p.γ/(2*p.R)
  let m:=p.ε/4
  scale g m (dust g m p.n (steps g m p.n))*(p.n:ℝ)/p.R^2
open scoped Classical in
def chosen (p:Params):ℝ:=if take p then stepSize p else LongTails.Algorithms.SeparableLogisticContactStep.rate p
def algorithm (p:Params):=gd p (chosen p)

end
end LongTails.Algorithms.SeparableLogisticThreeRowRate
