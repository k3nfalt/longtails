import LongTails.Proofs.PowerMarginOrbit

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)

def put (x : Pair ι α) (i : ι) (a b : α) := Function.update x i (a,b)

omit [Fintype ι] in
lemma opposite (a b : α) : turn i (put x i a b) = put x i b a := by
  simp [turn,put]

lemma first (hi : i ∉ S) (a b : α) :
    avg S f (put x i a b) = avg S f (put x i a a) := by
  unfold avg
  apply expect_congr rfl
  intro s _
  congr 1
  funext j
  by_cases h : j = i
  · simp [h,hi,put]
  simp [take,put,h]

noncomputable def half (f : (ι → α) → ℝ) (x : Pair ι α) (i : ι) (a : α) :=
  exp (avg (univ.erase i) f (put x i a a)/2)

lemma factor (a b : α) :
    exp (M f (put x i a b)) = half f x i a * half f x i b := by
  have ht := step (univ.erase i) f (put x i a b) i (notMem_erase i _)
  rw [insert_erase (mem_univ i),full,opposite,
    first _ f x i (notMem_erase _ _) a b,first _ f x i (notMem_erase _ _) b a] at ht
  rw [ht,add_div,exp_add]
  rfl

def exchange (i : ι) (v : Pair ι α × α × α) : Pair ι α × α × α :=
  (Function.update v.1 i v.2,v.1 i)

omit [Fintype ι] in
lemma twice : Function.Involutive (exchange (α:=α) i) := by
  rintro ⟨x,y⟩
  simp [exchange]

variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
lemma fold (h : Pair ι α → ℝ) :
    (∑ x, ∑ a, ∑ b, h (put x i a b)) = (∑ x, h x) * Fintype.card (α × α) := by
  have hh := Fintype.sum_equiv (Function.Involutive.toPerm _ (twice (α:=α) i))
    (fun v => h (exchange i v).1) (fun v => h v.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=fun v : Pair ι α × α × α => h v.1)] at hh
  simp only [exchange,Fintype.sum_prod_type] at hh
  simp [put,hh,mul_comm,mul_assoc,mul_left_comm]
  rw [← sum_mul]; ring

lemma rows (h u : Pair ι α → ℝ) (hc : ∀ x, (∑ a, ∑ b, h (put x i a b)) ≤
    ∑ a, ∑ b, u (put x i a b)) : (∑ x, h x) ≤ ∑ x, u x := by
  have hh := sum_le_sum (s:=univ) fun x _ => hc x
  rw [fold,fold] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

end LongTails.Proofs.PowerMarginOrbit
