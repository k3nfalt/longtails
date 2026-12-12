import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.Calculus.MeanValue

open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticShadow

lemma sigmoid_lip (x y : ℝ) : |Real.sigmoid y-Real.sigmoid x| ≤ |y-x| := by
  have hb (t : ℝ) : |Real.sigmoid t*(1-Real.sigmoid t)| ≤ 1 := by
    have hh := Real.sigmoid_nonneg t
    have hh' := Real.sigmoid_le_one t
    rw [abs_of_nonneg (mul_nonneg hh (by linarith))]
    nlinarith [sq_nonneg (Real.sigmoid t)]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sigmoid)
    (f' := fun t => Real.sigmoid t*(1-Real.sigmoid t)) (s := Set.univ)
    (fun z _ => (Real.hasDerivAt_sigmoid z).hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hb z) convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end LongTails.Proofs.SeparableLogisticShadow
