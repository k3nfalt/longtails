import LongTails.Proofs.SeparableLogisticTrajectory
import LongTails.Proofs.SeparableLogisticCornerBoxes

namespace LongTails.Proofs.SeparableLogisticLowSteps

open SeparableLogisticTrajectory SeparableLogisticCornerBoxes

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma consecutive (x : ι → E) (B : ℝ) (h : total x B (10^8)≤198) :
    ∃ t,2≤t ∧ t+2<10^8 ∧ (∑ i,weight x B t i)≤(tol:ℝ) ∧
    (∑ i,weight x B (t+1) i)≤(tol:ℝ) := by
  by_contra! hno
  let K : ℕ := 20000000
  have htK : 2+2*K+2<10^8 := by decide +kernel
  have steps (j : ℕ) (hj : j≤K) : (j:ℝ)*tol≤total x B (2+2*j) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,Nat.mul_zero,Nat.add_zero]
      exact Finset.sum_nonneg fun i _ => coeff_nonneg x B 2 i
    | succ j ih =>
      let t := 2+2*j
      have st := hno t (by dsimp [t]; omega) (by dsimp [t]; omega)
      have bound : (tol:ℝ)≤(∑ i,weight x B t i)+(∑ i,weight x B (t+1) i) := by
        have nn (s) : 0≤∑ i,weight x B s i := Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _
        rcases le_total (tol:ℝ) (∑ i,weight x B t i) with H|H
        · linarith only [H,nn (t+1)]
        · linarith only [st H,nn t]
      have prev : (j:ℝ)*tol≤total x B t := ih (by omega)
      rw [show 2+2*(j+1)=t+1+1 by dsimp [t]; omega,total_succ,total_succ,Nat.cast_succ]
      linarith only [prev,bound]
  have hh := (steps K le_rfl).trans (total_mono x B (show 2+2*K≤10^8 by omega))
  norm_num [K,tol] at hh h
  linarith

end LongTails.Proofs.SeparableLogisticLowSteps
