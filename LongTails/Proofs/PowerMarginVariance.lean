import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LongTails.Proofs.PowerMarginVariance
open Finset

variable {Ω : Type*} [Fintype Ω]

noncomputable def energy (w f : Ω → ℝ) (T : Ω → Ω) :=
  ∑ i, w i * (f i - f (T i)) ^ 2

lemma compose_le (w f : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T U : Equiv.Perm Ω) (ht : ∀ i, T (T i) = i) (hu : ∀ i, U (U i) = i)
    (htw : ∀ i, w (T i) = w i) (huw : ∀ i, w (U i) = w i)
    (h : ∀ i, T (U i) = U (T i)) :
    energy w f (fun i => T (U i)) ≤ energy w f T + energy w f U := by
  let g := fun i => w i * ((f i - f (T i)) ^ 2 + (f i - f (U i)) ^ 2 - (f i - f (T (U i))) ^ 2)
  have hs : 0 ≤ ∑ i, (g i + g (T i) + g (U i) + g (T (U i))) := by
    refine sum_nonneg (fun i _ => ?_)
    have h₁ : U (T i) = T (U i) := (h i).symm
    have h₂ : U (T (U i)) = T i := by rw [← h, hu]
    have h₃ : T (U (T i)) = U i := by rw [h₁, ht]
    unfold g
    rw [htw, huw, htw, huw, h₃, h₂, ht, ht, hu, h₁]
    exact (show 0 ≤ 2 * w i * (f i - f (T i) - f (U i) + f (T (U i)))^2 from
      mul_nonneg (mul_nonneg (by norm_num) (hw i)) (sq_nonneg _)).trans_eq (by ring)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, Equiv.sum_comp T g,
    Equiv.sum_comp U g, Equiv.sum_comp U (fun i => g (T i)), Equiv.sum_comp T g] at hs
  simp only [g, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hs
  unfold energy
  linarith only [hs]

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

def swap (s : Finset ι) : Equiv.Perm ((ι → α) × (ι → α)) :=
  let T := fun v : (ι → α) × (ι → α) =>
    (fun i => if i ∈ s then v.2 i else v.1 i, fun i => if i ∈ s then v.1 i else v.2 i)
  (show Function.Involutive T from by
    intro v
    apply Prod.ext <;> funext i <;> simp only [T] <;> split <;> rfl).toPerm T

noncomputable def law (p : α → ℝ) (x : ι → α) := ∏ i, p (x i)

noncomputable def joint (p : α → ℝ) (v : (ι → α) × (ι → α)) := law p v.1 * law p v.2

omit [Fintype α] in
lemma swap_weight (p : α → ℝ) (s : Finset ι) (v : (ι → α) × (ι → α)) :
    joint p (swap s v) = joint p v := by
  unfold joint law
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [swap, Function.Involutive.coe_toPerm]
  split <;> ring

omit [Fintype ι] [Fintype α] in
lemma swap_square (s : Finset ι) (v : (ι → α) × (ι → α)) : swap s (swap s v) = v := by
  apply Prod.ext <;> funext i <;>
    simp only [swap, Function.Involutive.coe_toPerm] <;> split <;> rfl

omit [Fintype ι] [Fintype α] in
lemma swap_comm (s t : Finset ι) (v : (ι → α) × (ι → α)) :
    swap s (swap t v) = swap t (swap s v) := by
  apply Prod.ext <;> funext i <;> simp only [swap, Function.Involutive.coe_toPerm] <;>
    split_ifs <;> rfl

lemma swaps (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (f : (ι → α) → ℝ) (s : Finset ι) :
    energy (joint p) (fun v => f v.1) (swap s) ≤
      ∑ i ∈ s, energy (joint p) (fun v => f v.1) (swap {i}) := by
  induction s using Finset.induction_on with
  | empty => simp [energy, swap]
  | @insert i s hi ih =>
    have he : (swap (insert i s) : ((ι → α) × (ι → α)) → _) =
        fun v => swap {i} (swap s v) := by
      funext v
      apply Prod.ext <;> funext j <;>
        by_cases hj : j = i <;> simp [swap, hj, hi]
    rw [sum_insert hi, he]
    have hw (v : (ι → α) × (ι → α)) : 0 ≤ joint p v :=
      mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hp _)
    exact (compose_le (joint p) (fun v => f v.1) hw (swap {i}) (swap s)
      (swap_square _) (swap_square _) (swap_weight _ _) (swap_weight _ _) (swap_comm _ _)).trans
      (add_le_add le_rfl ih)

lemma one_sided (w f : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Equiv.Perm Ω) (ht : ∀ i, T (T i) = i) (htw : ∀ i, w (T i) = w i)
    (a : Ω → ℝ) (ha : ∀ i, f i - f (T i) ≤ a i) :
    energy w f T ≤ ∑ i, 2 * w i * (a i)^2 := by
  let g := fun i => w i * (a i)^2
  refine (sum_le_sum (g := fun i => g i + g (T i)) ?_).trans ?_
  · intro i _
    dsimp only [g]
    rw [htw, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have hh := ha (T i)
    rw [ht] at hh
    rcases le_total (f (T i)) (f i) with h | h
    · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (ha i) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← neg_sq, neg_sub]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr h) hh 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [sum_add_distrib, Equiv.sum_comp T g, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold g; exact le_of_eq (by ring)

lemma law_total (p : α → ℝ) (hp : ∑ a, p a = 1) :
    ∑ x : ι → α, law p x = 1 := by
  simpa [hp, law] using (Fintype.prod_sum (fun (_ : ι) (a : α) => p a)).symm

lemma variance (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (f : (ι → α) → ℝ) (a : (ι → α) → ι → ℝ)
    (ha : ∀ x y i, f x - f (swap {i} (x,y)).1 ≤ a x i) :
    (∑ x, ∑ y, law p x * law p y * (f x - f y)^2) ≤
      ∑ x, 2 * law p x * ∑ i, (a x i)^2 := by
  have h := swaps p hp f univ
  have hpair : energy (joint p) (fun v => f v.1) (swap univ) =
      ∑ x, ∑ y, law p x * law p y * (f x - f y)^2 := by
    simp [energy, Fintype.sum_prod_type, swap, joint]
  rw [hpair] at h
  refine h.trans ((sum_le_sum (fun i _ => one_sided (joint p) (fun v => f v.1)
    (fun v => mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hp _))
    (swap {i}) (swap_square _) (swap_weight _ _) (fun v => a v.1 i) (fun v => ha _ _ i))).trans ?_)
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  simp only [joint, ← mul_sum]
  have he (y : ι → α) : 2 * (law p x * law p y) * (∑ i, a x i ^ 2) =
      law p y * (2 * law p x * (∑ i, a x i ^ 2)) := by ring
  simp_rw [he]
  rw [← sum_mul, law_total p ht, one_mul]

end LongTails.Proofs.PowerMarginVariance
