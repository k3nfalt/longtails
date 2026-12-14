import LongTails.Proofs.LogisticNeighborStep
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

variable {d : ℕ}

def orbit (C : Chain d) (β : ℝ) (z : State d) (t : ℕ) := (gd C β z)^[t] z

lemma orbit_succ (C : Chain d) (β : ℝ) (z : State d) (t : ℕ) :
    orbit C β z (t+1) = gd C β z (orbit C β z t) :=
  Function.iterate_succ_apply' _ _ _

attribute [local fun_prop] Differentiable.inner

lemma orbit_smooth (C : Chain d) (β : ℝ) (t : ℕ) :
    Differentiable ℝ (fun z => orbit C β z t) := by
  induction t with
  | zero => exact differentiable_id
  | succ t ih =>
    simp only [orbit_succ, gd, helper]
    fun_prop

end LongTails.Proofs.LogisticNeighbor
