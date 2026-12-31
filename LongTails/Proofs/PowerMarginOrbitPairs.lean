import LongTails.Proofs.PowerMarginOrbitCoins

open Finset Real
open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginOrbit
open OracleTemplate.NonconvexFiniteSum

variable {k d : ℕ}

abbrev Bits (d : ℕ) := Fin d → Bool

noncomputable def loss (A B : Fin k → Fin d → ℝ) (z : Fin d → ℝ)
    (s : Fin k → Bits d) :=
  -∑ j, ((∑ i, flipValue (A i j) (B i j) (s i j))-z j)^2

lemma squared (A B : Fin k → Fin d → ℝ) (z : Fin d → ℝ) (x : Pair (Fin k) (Bits d)) :
    exp (M (loss A B z) x) ≤
    ∏ i, ∏ j, exp (-((flipValue (A i j) (B i j) ((x i).1 j)-
      flipValue (A i j) (B i j) ((x i).2 j))/2)^2) := by
  simp_rw [←exp_sum,sum_neg_distrib]
  rw [exp_le_exp,sum_comm]
  unfold M loss
  rw [expect_neg_distrib,expect_sum_comm]
  apply neg_le_neg
  refine sum_le_sum fun j _ => ?_
  have hh := choice_cost (fun i t =>
    flipValue (A i j) (B i j) ((if t then (x i).1 else (x i).2) j)) (z j)
  simpa only [ite_true,Bool.false_eq_true,ite_false,take] using hh

lemma one_row (A B : Fin d → ℝ) :
    (𝔼 x : Bits d × Bits d, ∏ j, exp (-((flipValue (A j) (B j) (x.1 j)-
      flipValue (A j) (B j) (x.2 j))/2)^2)) = ∏ j, (1+exp (-(B j)^2))/2 := by
  let F (j : Fin d) (t : Bool × Bool) :=
    exp (-((flipValue (A j) (B j) t.1-flipValue (A j) (B j) t.2)/2)^2)
  let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Bool) (fun _ => Bool)
  refine (Fintype.expect_equiv e.symm _ (fun x => ∏ j, F j (x j)) (fun x => rfl)).trans ?_
  rw [tensor F]
  exact prod_congr rfl (fun j _ => coin_cost _ _)

noncomputable def allowance (B : Fin k → Fin d → ℝ) :=
  (Fintype.card (Pair (Fin k) (Bits d)):ℝ)*∏ i, ∏ j, (1+exp (-(B i j)^2))/2

lemma terminal (A B : Fin k → Fin d → ℝ) (z : Fin d → ℝ) :
    pressure (loss A B z) ≤ allowance B := by
  let F (i : Fin k) (x : Bits d × Bits d) := ∏ j, exp (-((flipValue (A i j) (B i j) (x.1 j)-
      flipValue (A i j) (B i j) (x.2 j))/2)^2)
  have ht : (𝔼 x : Pair (Fin k) (Bits d), exp (M (loss A B z) x)) ≤
      𝔼 x : Pair (Fin k) (Bits d), ∏ i, F i (x i) :=
    expect_le_expect fun x _ => squared A B z x
  have hh (i : Fin k) : (𝔼 x, F i x) = ∏ j, (1+exp (-(B i j)^2))/2 := one_row _ _
  rw [tensor F] at ht
  simp_rw [hh] at ht
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),mul_comm] at ht
  exact ht

end LongTails.Proofs.PowerMarginOrbit
