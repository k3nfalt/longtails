import LongTails.Algorithms.SeparableLogisticIntervalChoice

open LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Algorithms.SeparableLogisticVirtualFace
noncomputable section

def root (n c:ℝ) : ℝ :=
  let b:=3*(n-c)+5
  c+1+(b-Real.sqrt (b^2+108*(n-4)))/108

def rank (n c:ℝ):ℕ:=⌊root n c⌋₊+1
def bound (n:ℕ)(c:ℝ)(J:ℕ):ℕ:=
  ⌈16*n*c⌉₊ + (1+(J+1)*⌈1024*n*c^2⌉₊)^(rank n c)+1

def cap (p:Params):ℕ:=
  let c:=(p.R/p.γ)^2
  let J:=⌈Real.log (16*c*max (p.n:ℝ) (1/p.ε))/Real.log 2⌉₊
  bound p.n c J

def scale (p:Params):ℝ:=
  let n:ℕ:=p.n
  let g:=p.γ/(2*p.R)
  let m:=min (1/2) ((n:ℝ)*p.ε/2)
  max (LongTails.Algorithms.SeparableLogisticLossGD.scale g m n (cap p)) ((n:ℝ)/m^2)

end
end LongTails.Algorithms.SeparableLogisticVirtualFace
