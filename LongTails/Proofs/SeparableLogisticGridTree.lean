import LongTails.Proofs.SeparableLogisticCornerGrid

namespace LongTails.Proofs.SeparableLogisticGridTree

open SeparableLogisticCornerGrid

inductive Covered (mode : Bool) : Grid → Prop where
  | leaf (g : Grid) (n : ℕ) (h : check mode n g=true) : Covered mode g
  | split (g : Grid) (h₀ : Covered mode (cut g false)) (h₁ : Covered mode (cut g true)) : Covered mode g

end LongTails.Proofs.SeparableLogisticGridTree
