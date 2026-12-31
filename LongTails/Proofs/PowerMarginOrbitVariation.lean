import LongTails.Proofs.PowerMarginOrbitNorm
import LongTails.Proofs.PowerMarginOrbitMean

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)
variable [Fintype α] [Nonempty α]

lemma reduce (T : Finset ι) (h : Disjoint S T) :
    (∑ x : Pair ι α, exp (M g x)*|avg S f x|) ≤
      3^T.card * ∑ x, exp (M g x)*|avg (T ∪ S) f x| := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have he := disjoint_insert_right.mp h
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,insert_union]
    exact (ih he.2).trans (mul_le_mul_of_nonneg_left
      (strip _ _ _ i (by simp [hi,he.1])) (by positivity))

lemma weighted {h : (ι → α) → ℝ}
    (hd : ∀ a b : ι → α, (∀ j ∈ S, a j = b j) → h a = h b) {r : ℝ}
    (hs : ∀ a, |h a| ≤ r) :
    (∑ x : Pair ι α, exp (M g x)*M (fun a => h a*f a) x) ≤
      r*3^S.card * ∑ x, exp (M g x)*|M f x| := by
  have hh := reduce Sᶜ f g S disjoint_compl_left
  simp only [union_compl,full] at hh
  rw [constant Sᶜ _ _ (fun a b he => hd a b (by simpa using he)),mul_assoc]
  have hr := (abs_nonneg _).trans (hs (Classical.ofNonempty))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hr)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm r]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _))) (exp_pos _).le

end LongTails.Proofs.PowerMarginOrbit
