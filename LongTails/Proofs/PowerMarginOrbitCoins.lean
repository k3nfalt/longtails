import LongTails.Proofs.PowerMarginOrbitUnary
import LongTails.Proofs.PowerMarginHash

open Finset Real
open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginOrbit
open OracleTemplate.NonconvexFiniteSum

variable {k d : ℕ}

lemma choice_cost (v : Fin k → Bool → ℝ) (z : ℝ) :
    (∑ i, ((v i true-v i false)/2)^2) ≤
      𝔼 s : Fin k → Bool, ((∑ i, v i (s i))-z)^2 := by
  induction k generalizing z with
  | zero => simpa using sq_nonneg z
  | succ k ih =>
    rw [expect_function_succ,Fin.sum_univ_succ]
    have he (b : Bool) (s : Fin k → Bool) :
        ((∑ i, v i ((Fin.cons b s : Fin (k+1) → Bool) i))-z)^2 =
        ((∑ i, v i.succ (s i))-(z-v 0 b))^2 := by
      simp [Fin.sum_univ_succ]
      ring
    simp_rw [he]
    have hb (g : Bool → ℝ) : (𝔼 b, g b) = (g true+g false)/2 := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]; norm_num
    rw [hb,←expect_add_distrib,expect_div]
    have hx (x : ℝ) :
        ((x-(z-v 0 true))^2+(x-(z-v 0 false))^2)/2 =
          ((v 0 true-v 0 false)/2)^2+(x-(z-(v 0 true+v 0 false)/2))^2 := by ring
    simp_rw [hx,expect_add_distrib,Fintype.expect_const]
    exact add_le_add le_rfl (ih (fun i => v i.succ) _)

lemma tensor {α : Type} [Fintype α] (f : Fin k → α → ℝ) :
    (𝔼 a : Fin k → α, ∏ i, f i (a i)) = ∏ i, 𝔼 x, f i x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [expect_function_succ,Fin.prod_univ_succ]
    have he (x : α) (a : Fin k → α) :
        (∏ i, f i ((Fin.cons x a : Fin (k+1) → α) i)) = f 0 x * ∏ i, f i.succ (a i) := by
      simp [Fin.prod_univ_succ]
    simp_rw [he,←mul_expect,←expect_mul,ih (fun i => f i.succ)]

lemma coins {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [←Finset.expect_product,univ_product_univ]

noncomputable def flipValue (a b : ℝ) (j : Bool) := if j then a+b else a-b

lemma coin_cost (a b : ℝ) :
    (𝔼 x : Bool × Bool, exp (-((flipValue a b x.1 - flipValue a b x.2)/2)^2)) =
      (1+exp (-b^2))/2 := by
  have h (x y : Bool) : ((flipValue a b x-flipValue a b y)/2)^2 =
      if x=y then 0 else b^2 := by
    cases x <;> cases y <;> simp [flipValue]; ring
  rw [coins]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  norm_num [h]
  ring

end LongTails.Proofs.PowerMarginOrbit
