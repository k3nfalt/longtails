import LongTails.Proofs.PowerMarginReport

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}


namespace Shift

variable {α : Type} [Fintype α] (c : α → ℝ) (A : α → Shift S)

noncomputable def collect : Shift S where
  M i t := ∑ j, c j • (A j).M i t
  past i t u he := sum_congr rfl fun j _ => by rw [(A j).past _ _ _ he]
  null i t v := by simp only [LinearMap.sum_apply,LinearMap.smul_apply,
    Shift.null,smul_zero,sum_const_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma contents (k : ℕ) (t : Tape n) (x : E) :
    (collect c A).carried k t x = ∑ j, c j • (A j).carried k t x := by
  simp only [carried,collect,upto,LinearMap.sum_apply,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  split <;> simp [LinearMap.sum_apply]

omit [FiniteDimensional ℝ V] in
lemma collective {B : α → ℝ}
    (h : ∀ j, Checked (fun i => pack F ((A j).bump i)) (B j)) :
    Checked (fun i => pack F ((collect c A).bump i)) (∑ j, |c j| * B j) := by
  have hn (j : α) (i : Fin n) : Nice ((A j).bump i) :=
    PowerMarginAmplify.nice _ (rest_nice F _)
  have he (i : Fin n) : (collect c A).bump i = ∑ j, c j • (A j).bump i := by
    funext t x
    simp only [bump,collect,applyOp,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply]
  have hf (i : Fin n) : pack F ((collect c A).bump i) = ∑ j, c j • pack F ((A j).bump i) := by
    rw [he,sum_pack F _ (fun j _ => (hn j i).scale _)]
    exact sum_congr rfl fun j _ => by_scalar _ (hn j i) _
  intro u hu
  have hh : combine u (fun i => pack F ((collect c A).bump i)) =
      ∑ j, c j • combine u (fun i => pack F ((A j).bump i)) := by
    simp only [combine,hf,Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => smul_comm _ _ _
  rw [hh]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j u hu) (abs_nonneg _)

end Shift

end LongTails.Proofs.PowerMarginReport
