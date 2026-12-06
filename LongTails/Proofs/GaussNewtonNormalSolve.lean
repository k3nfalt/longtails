import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.GaussNewtonWoodbury

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def normal (A : E →L[ℝ] Y) (lam : ℝ) : E →L[ℝ] E :=
  A.adjoint.comp A + lam • ContinuousLinearMap.id ℝ E

@[simp] lemma normal_apply (A : E →L[ℝ] Y) (lam : ℝ) (v : E) :
    normal A lam v = A.adjoint (A v) + lam • v := rfl

lemma normal_coercive (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive ((innerSL ℝ).comp (normal A lam)) := by
  refine ⟨lam, hlam, ?_⟩
  intro v
  change lam * ‖v‖ * ‖v‖ ≤ ⟪A.adjoint (A v) + lam • v, v⟫
  rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖A v‖]

def normalEquiv (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) : E ≃L[ℝ] E :=
  (normal_coercive A hlam).continuousLinearEquivOfBilin

lemma normalEquiv_apply (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (v : E) :
    normalEquiv A hlam v = normal A lam v := by
  apply ext_inner_right ℝ
  intro w
  exact (normal_coercive A hlam).continuousLinearEquivOfBilin_apply v w

def solve (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (b : E) : E :=
  (normalEquiv A hlam).symm b

def step (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) : E :=
  -A.adjoint (solve A.adjoint hlam r)

end LongTails.Proofs.GaussNewtonWoodbury
