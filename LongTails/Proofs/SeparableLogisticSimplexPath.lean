import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.SeparableLogisticShadow

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticShadow
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSimplexPath

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def path (y : ι → E) (h : E) (B : ℝ) : ℕ → E
  | 0 => (1/2:ℝ) • ((∑ j,y j)+h)
  | t+1 =>
    let w := path y h B t
    w + (∑ i, Real.sigmoid (-(B*⟪w,y i⟫)) • y i) + Real.sigmoid (-(B*⟪w,h⟫)) • h

end LongTails.Proofs.SeparableLogisticSimplexPath
