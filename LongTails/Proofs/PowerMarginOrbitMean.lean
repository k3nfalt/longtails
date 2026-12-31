import LongTails.Proofs.PowerMarginOrbitFactor

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)
variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
lemma total :
    (∑ x : Pair ι α, exp (M g x)*avg S f x) =
      ∑ x, exp (M g x)*f (fun i => (x i).1) := by
  induction S using Finset.induction_on with
  | empty => simp [avg]
  | @insert i S hi ih =>
    have h := Fintype.sum_equiv (Function.Involutive.toPerm _ (turn_self (α:=α) · i))
      (fun x => exp (M g x)*avg S f (turn i x))
      (fun x => exp (M g x)*avg S f x)
      (fun x => by change _ = exp (M g (turn i x))*avg S f (turn i x); rw [invariant])
    simp_rw [fun x => step S f x i hi,←mul_div_assoc,mul_add]
    rw [←sum_div,sum_add_distrib,h,ih,add_self_div_two]

omit [Nonempty α] in
lemma constant {h : (ι → α) → ℝ}
    (hd : ∀ a b : ι → α, (∀ j ∉ S, a j = b j) → h a = h b) :
    (∑ x : Pair ι α, exp (M g x)*M (fun a => h a*f a) x) =
      ∑ x, exp (M g x)*(h (fun i => (x i).1)*avg S f x) := by
  have hh (x : Pair ι α) :
      h (fun i => (x i).1)*avg S f x = avg S (fun a => h a*f a) x := by
    rw [avg,avg,mul_expect]
    refine expect_congr rfl fun s _ => ?_
    rw [hd (fun i => (x i).1) (fun j => if j ∈ S then take s x j else (x j).1)
      (fun j hj => by simp [hj])]
  simp_rw [hh,←full (fun a => h a*f a)]
  rw [total,total]

end LongTails.Proofs.PowerMarginOrbit
