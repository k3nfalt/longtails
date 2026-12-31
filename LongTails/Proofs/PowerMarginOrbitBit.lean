import LongTails.Proofs.PowerMarginOrbitPrice
import LongTails.Proofs.PowerMarginOrbitUnary

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)
variable [Fintype α] [Nonempty α]

open DuelingBinaryTesting

omit [Nonempty α] [Fintype α] in
lemma pull (p : (ι → α) → ℝ) (q w : ℝ) :
    M (fun a => mix (p a) (f a) (g a)-w) x =
      mix q (M f x) (M g x) + M (fun a => (p a-q)*(f a-g a)) x-w := by
  have h (a) : mix (p a) (f a) (g a)-w =
      q*f a+(1-q)*g a+(p a-q)*(f a-g a)-w := by unfold mix; ring
  simp_rw [h]
  simp only [M,expect_sub_distrib,expect_add_distrib,←mul_expect,
    Fintype.expect_const,mix]

lemma binary {p : (ι → α) → ℝ} {r q : ℝ}
    (hq : q ∈ Set.Icc (1/4:ℝ) (3/4)) (hr : 0 ≤ r)
    (hs : ∀ a, |p a-q| ≤ r)
    (hd : ∀ a b : ι → α, (∀ j ∈ S, a j = b j) → p a = p b)
    (ht : r*3^S.card ≤ 1/4) :
    pressure (fun a => mix (p a) (f a) (g a)-8*(r*3^S.card)^2) ≤
      mix q (pressure f) (pressure g) := by
  let c := r*3^S.card
  let H (a) := mix (p a) (f a) (g a)-8*c^2
  let z (a) := (p a-q)*(f a-g a)
  have hv := weighted S (fun a => f a-g a) H
    (h:=fun a => p a-q) (fun a b h => by rw [hd a b h]) hs
  have he (x : Pair ι α) : M (fun a => f a-g a) x = M f x-M g x :=
    by simp [M,expect_sub_distrib]
  simp_rw [he] at hv
  have hg (x : Pair ι α) :
      exp (M H x)*(1+c*|M f x-M g x|-M z x) ≤ mix q (exp (M f x)) (exp (M g x)) := by
    unfold H
    rw [pull f g x p q]
    exact price (by positivity) ht hq _ _ _
  have hh := sum_le_sum (s:=univ) fun x _ => hg x
  simp only [mix,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,
    show ∀ x, exp (M H x)*(c*|M f x-M g x|)=c*(exp (M H x)*|M f x-M g x|) by
      intros; ring,←mul_sum] at hh
  change (∑ x : Pair ι α, exp (M H x)*M z x) ≤ c*_ at hv
  change pressure H ≤ _
  unfold pressure mix
  linarith only [hv,hh]

end LongTails.Proofs.PowerMarginOrbit
