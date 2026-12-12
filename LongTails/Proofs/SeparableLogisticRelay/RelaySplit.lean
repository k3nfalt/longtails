import LongTails.Proofs.SeparableLogisticRelay.RelayBranch
namespace LogisticUniformRelay
open Set LongTails.Proofs.SeparableLogisticPlanarShooting
def spanLength (f:ℝ→ℝ) (ok:ℝ→Prop) (D:ℝ):Prop:=
  ∃a b:ℝ,a≤b ∧ b-a≤D ∧ ((f a=0 ∧ f b=1) ∨ (f a=1 ∧ f b=0)) ∧ ∀z∈Icc a b,ok z ∧ f z∈Icc 0 1
end LogisticUniformRelay
