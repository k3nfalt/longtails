import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticMixedBurn

structure State where
  t : ℤ
  u : ℤ
  v : ℤ
deriving DecidableEq

def Good (N : ℤ) (x : State) : Prop :=
  (x.t= -3 ∨ x.t= -1 ∨ x.t=1) ∧ 1≤x.v ∧ x.v≤N ∧ x.v≤x.u ∧ x.u-x.v≤6*N ∧
  (∃ k : ℤ,x.v=N-2*k) ∧ (∃ k : ℤ,x.u-x.v=2*k) ∧
  (x.t=1 → x.v<N)

def terminal (N : ℤ) (x : State) : Prop := x.t= -1 ∧ x.u=7*N ∧ x.v=N

def rank (x : State) := 3*(x.u+x.v)+x.t


end LongTails.Proofs.SeparableLogisticMixedBurn
