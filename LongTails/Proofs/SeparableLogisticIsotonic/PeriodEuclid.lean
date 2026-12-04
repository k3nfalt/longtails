import LongTails.Proofs.SeparableLogisticPeriodicGram
import Mathlib.Analysis.InnerProductSpace.GramMatrix
namespace LogisticRenewal.Period
open scoped RealInnerProductSpace
lemma finite_realization {J E:Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x:J→E):
    ∃y:J→EuclideanSpace ℝ J,(∀i j,⟪y i,y j⟫=⟪x i,x j⟫) ∧ ∀i,‖y i‖=‖x i‖:=by
  obtain ⟨y,gram⟩:=LongTails.Proofs.SeparableLogisticPeriodicGram.realize _ (Matrix.posSemidef_gram ℝ x)
  refine ⟨y,gram,fun i=>?_⟩
  have z:=gram i i;change ⟪y i,y i⟫=⟪x i,x i⟫ at z;rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
  nlinarith only [z,norm_nonneg (y i),norm_nonneg (x i)]
end LogisticRenewal.Period
