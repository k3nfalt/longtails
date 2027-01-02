import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section

open Finset
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {ι : Type} [DecidableEq ι]

def words (S : Finset ι) := S.toList.permutations.toFinset

lemma words_mem {S : Finset ι} {l : List ι} :
    l ∈ words S ↔ l.Nodup ∧ ∀ j, j ∈ l ↔ j ∈ S := by
  rw [words, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr S.nodup_toList, fun j => h.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hl, hm⟩
    exact (List.perm_ext_iff_of_nodup hl S.nodup_toList).mpr
      fun j => (hm j).trans Finset.mem_toList.symm

lemma words_cons {S : Finset ι} {i : ι} {l : List ι} :
    i :: l ∈ words S ↔ i ∈ S ∧ l ∈ words (S.erase i) := by
  simp only [words_mem, List.nodup_cons, List.mem_cons, mem_erase]
  grind

lemma words_card (S : Finset ι) : (words S).card = Nat.factorial S.card := by
  rw [words, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, length_toList]

lemma words_nonempty (S : Finset ι) : (words S).Nonempty :=
  ⟨S.toList, words_mem.mpr ⟨S.nodup_toList, fun _ => mem_toList⟩⟩

lemma words_empty : words (∅ : Finset ι) = {[]} := by
  simp [words, List.permutations]

lemma words_sum {S : Finset ι} (h : S.Nonempty) (f : List ι → ℝ) :
    (∑ l ∈ words S, f l) =
      ∑ i ∈ S, ∑ l ∈ words (S.erase i), f (i :: l) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun p _ => p.1 :: p.2) (fun p hp => words_cons.mpr (mem_sigma.mp hp))
    ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,l⟩ _ ⟨j,r⟩ _ he
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  · intro l hl
    cases l with
    | nil =>
      obtain ⟨i, hi⟩ := h
      exact False.elim (List.not_mem_nil ((words_mem.mp hl).2 i |>.mpr hi))
    | cons i l => exact ⟨⟨i, l⟩, mem_sigma.mpr (words_cons.mp hl), rfl⟩

lemma words_avg {S : Finset ι} (h : S.Nonempty) (f : List ι → ℝ) :
    (𝔼 l ∈ words S, f l) =
      𝔼 i ∈ S, 𝔼 l ∈ words (S.erase i), f (i :: l) := by
  simp only [expect_eq_sum_div_card, words_card]
  rw [words_sum h]
  have hr : S.card.factorial = S.card * (S.card - 1).factorial := by
    have hh := Nat.factorial_succ (S.card - 1)
    rwa [Nat.sub_add_cancel (card_pos.mpr h)] at hh
  rw [hr, Nat.cast_mul, mul_comm, div_mul_eq_div_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [card_erase_of_mem hi]

end LongTails.Proofs.Rpcd

end

noncomputable section

open Finset
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {ι : Type} [DecidableEq ι]

def av (S : Finset ι) (f : List ι → ℝ) : ℝ := 𝔼 l ∈ words S, f l

lemma av_next {S : Finset ι} (h : S.Nonempty) (f : List ι → ℝ) :
    av S f = 𝔼 i ∈ S, av (S.erase i) (fun l => f (i :: l)) := words_avg h f

lemma av_erase (S : Finset ι) (j : ι) (hj : j ∈ S) (f : List ι → ℝ) :
    av S (fun l => f (l.erase j)) = av (S.erase j) f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rw [av_next ⟨j,hj⟩, expect_eq_sum_div_card, div_eq_iff (by exact_mod_cast
      (card_pos.mpr (show S.Nonempty from ⟨j,hj⟩)).ne')]
    rw [← add_sum_erase _ _ hj]
    simp only [List.erase_cons_head]
    have hsum : (∑ i ∈ S.erase j, av (S.erase i) (fun l => f ((i :: l).erase j))) =
        (S.erase j).card * av (S.erase j) f := by
      by_cases h : (S.erase j).Nonempty
      · rw [av_next h f, expect_eq_sum_div_card, mul_div_cancel₀ _ (by exact_mod_cast
          (card_pos.mpr h).ne')]
        apply sum_congr rfl
        intro i hi
        obtain ⟨hne, his⟩ := mem_erase.mp hi
        simp only [List.erase_cons_tail (show ¬(i == j) by simpa using hne)]
        rw [ih _ (erase_ssubset his) (mem_erase.mpr ⟨Ne.symm hne, hj⟩)
          (fun l => f (i :: l)), erase_right_comm]
      · simp [not_nonempty_iff_eq_empty.mp h]
    rw [hsum]
    have hc : ((S.erase j).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one hj
    linear_combination av (S.erase j) f * hc

def variance (S : Finset ι) (f : List ι → ℝ) : ℝ :=
  av S (fun l => f l ^ 2) - (av S f) ^ 2

lemma variance_eq (S : Finset ι) (f : List ι → ℝ) :
    variance S f = av S (fun l => (f l - av S f) ^ 2) := by
  unfold variance av
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    ← mul_expect, expect_const (words_nonempty S)]
  ring

lemma variance_nonneg (S : Finset ι) (f : List ι → ℝ) : 0 ≤ variance S f := by
  rw [variance_eq]
  exact expect_nonneg fun _ _ => sq_nonneg _

def child (S : Finset ι) (f : List ι → ℝ) (i : ι) : ℝ :=
  av (S.erase i) fun l => f (i :: l)

lemma variance_next {S : Finset ι} (h : S.Nonempty) (f : List ι → ℝ) :
    variance S f =
      𝔼 i ∈ S, (variance (S.erase i) (fun l => f (i :: l)) +
        (child S f i - av S f) ^ 2) := by
  unfold variance
  rw [av_next h (fun l => f l ^ 2)]
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    ← mul_expect, expect_const h, child]
  rw [← av_next h f]
  ring

lemma order_variance (S : Finset ι) (f : List ι → ℝ) (g : ι → List ι → ℝ) :
    variance S f ≤ ∑ j ∈ S, variance S (fun l => f l - g j (l.erase j)) := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h, variance, av, words_empty, sq]
    let d := fun (j : ι) (l : List ι) => f l - g j (l.erase j)
    let w := fun (j i : ι) => variance (S.erase i) (fun l => d j (i :: l)) +
      (child S (d j) i - av S (d j)) ^ 2
    have dec (j : ι) : variance S (d j) = 𝔼 i ∈ S, w j i := variance_next h _
    change _ ≤ ∑ j ∈ S, variance S (d j)
    simp_rw [dec]
    rw [← expect_sum_comm, variance_next h f]
    apply expect_le_expect
    intro i hi
    rw [← add_sum_erase _ _ hi, add_comm (w i i)]
    refine add_le_add ?_ ?_
    · apply (ih (S.erase i) (erase_ssubset hi) (fun l => f (i :: l))
        (fun j l => g j (i :: l))).trans
      apply sum_le_sum
      intro j hj
      have hne := Ne.symm (mem_erase.mp hj).1
      unfold w d
      simp only [List.erase_cons_tail (show ¬(i == j) by simpa using hne)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hmean : child S (d i) i - av S (d i) = child S f i - av S f := by
        have hdel := av_erase S i hi (g i)
        unfold av at hdel
        simp only [child, d, List.erase_cons_head, av, expect_sub_distrib, hdel]
        ring
      unfold w
      rw [hmean]
      exact le_add_of_nonneg_left (variance_nonneg _ _)

end LongTails.Proofs.Rpcd

end

noncomputable section

open Finset

namespace LongTails.Proofs.Rpcd

variable {ι : Type} [DecidableEq ι]

def thin (S : Finset ι) (t : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (t ^ T.card * (1-t) ^ (S.card - T.card)) * f T

omit [DecidableEq ι] in
lemma thin_empty (t : ℝ) (f : Finset ι → ℝ) : thin ∅ t f = f ∅ := by
  simp [thin]

lemma thin_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (t : ℝ) (f : Finset ι → ℝ) :
    thin (insert i S) t f =
      (1-t) * thin S t f + t * thin S t (fun T => f (insert i T)) := by
  unfold thin
  rw [sum_powerset_insert hi, mul_sum, mul_sum, card_insert_of_notMem hi]
  congr 1
  · apply sum_congr rfl
    intro T ht
    have hc := card_le_card (mem_powerset.mp ht)
    rw [show S.card + 1 - T.card = (S.card - T.card) + 1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro T ht
    rw [card_insert_of_notMem (show i ∉ T from fun h => hi (mem_powerset.mp ht h)),
      Nat.add_sub_add_right, pow_succ]
    ring

lemma thin_one (S : Finset ι) (f : Finset ι → ℝ) : thin S 1 f = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact thin_empty _ _
  | @insert i S hi ih => simp [thin_insert hi, ih]

lemma thin_zero (S : Finset ι) (f : Finset ι → ℝ) : thin S 0 f = f ∅ := by
  induction S using Finset.induction_on with
  | empty => exact thin_empty _ _
  | @insert i S hi ih => simp [thin_insert hi, ih]

lemma thin_const (S : Finset ι) (t c : ℝ) : thin S t (fun _ => c) = c := by
  induction S using Finset.induction_on with
  | empty => exact thin_empty _ _
  | @insert i S hi ih => rw [thin_insert hi, ih]; ring

omit [DecidableEq ι] in
lemma thin_mono {S : Finset ι} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f g : Finset ι → ℝ} (h : ∀ T ⊆ S, f T ≤ g T) : thin S t f ≤ thin S t g :=
  sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (h T (mem_powerset.mp hT))
    (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))

omit [DecidableEq ι] in
lemma thin_congr {S : Finset ι} {t : ℝ} {f g : Finset ι → ℝ}
    (h : ∀ T ⊆ S, f T = g T) : thin S t f = thin S t g :=
  sum_congr rfl fun T hT => congrArg (_ * ·) (h T (mem_powerset.mp hT))

omit [DecidableEq ι] in
lemma thin_sub (S : Finset ι) (t : ℝ) (f g : Finset ι → ℝ) :
    thin S t (fun T => f T - g T) = thin S t f - thin S t g := by
  simp only [thin, mul_sub, sum_sub_distrib]

omit [DecidableEq ι] in
lemma thin_mul (S : Finset ι) (t c : ℝ) (f : Finset ι → ℝ) :
    thin S t (fun T => c * f T) = c * thin S t f := by
  unfold thin
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq ι] in
lemma thin_sum {κ : Type} (S : Finset ι) (t : ℝ) (U : Finset κ)
    (f : Finset ι → κ → ℝ) :
    thin S t (fun T => ∑ i ∈ U, f T i) = ∑ i ∈ U, thin S t (fun T => f T i) := by
  simp only [thin, mul_sum]
  rw [sum_comm]

def slope (S : Finset ι) (t : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ i ∈ S, thin (S.erase i) t (fun T => f (insert i T) - f T)

lemma slope_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (t : ℝ) (f : Finset ι → ℝ) :
    slope (insert i S) t f = thin S t (fun T => f (insert i T)) - thin S t f +
      ((1-t) * slope S t f + t * slope S t (fun T => f (insert i T))) := by
  unfold slope
  rw [sum_insert hi, erase_insert hi, thin_sub, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hn : i ≠ j := by rintro rfl; contradiction
  rw [erase_insert_of_ne hn, thin_insert (show i ∉ S.erase j from
    fun h => hi (mem_erase.mp h).2)]
  simp_rw [insert_comm j i]

lemma thin_deriv (S : Finset ι) (t : ℝ) (f : Finset ι → ℝ) :
    HasDerivAt (fun u => thin S u f) (slope S t f) t := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [thin_empty, slope, sum_empty]
    exact hasDerivAt_const _ _
  | @insert i S hi ih =>
    simp only [thin_insert hi, slope_insert hi]
    convert (((hasDerivAt_id' t).const_sub (1:ℝ)).mul (ih f)).add
      ((hasDerivAt_id' t).mul (ih (fun T => f (insert i T)))) using 1
    ring

lemma thin_hit {S : Finset ι} {i : ι} (hi : i ∈ S) (t : ℝ) (f : Finset ι → ℝ) :
    thin S t (fun T => if i ∈ T then f T else 0) =
      t * thin (S.erase i) t (fun T => f (insert i T)) := by
  conv_lhs => rw [← insert_erase hi, thin_insert (notMem_erase i S)]
  have he : thin (S.erase i) t (fun T => if i ∈ T then f T else 0) = 0 := by
    refine (thin_congr (g := fun _ => 0) ?_).trans (thin_const _ _ _)
    intro T ht
    simp [show i ∉ T from fun h => notMem_erase _ _ (ht h)]
  simp [he]

lemma thin_drop {S : Finset ι} {i : ι} (hi : i ∈ S) (t : ℝ) (f : Finset ι → ℝ) :
    thin S t (fun T => f (T.erase i)) = thin (S.erase i) t f := by
  conv_lhs => rw [← insert_erase hi, thin_insert (notMem_erase i S)]
  have he : thin (S.erase i) t (fun T => f (T.erase i)) = thin (S.erase i) t f :=
    thin_congr fun T ht => by rw [erase_eq_of_notMem (show i ∉ T from
      fun h => notMem_erase _ _ (ht h))]
  have hf : thin (S.erase i) t (fun T => f ((insert i T).erase i)) =
      thin (S.erase i) t f := thin_congr fun T ht => by
    rw [erase_insert (show i ∉ T from fun h => notMem_erase _ _ (ht h))]
  rw [he, hf]
  ring

lemma thin_balance (S : Finset ι) (t : ℝ) (f : ι → Finset ι → ℝ) :
    thin S t (fun T => ∑ i ∈ T, f i T) =
      t * ∑ i ∈ S, thin (S.erase i) t (fun T => f i (insert i T)) := by
  have he : thin S t (fun T => ∑ i ∈ T, f i T) =
      thin S t (fun T => ∑ i ∈ S, if i ∈ T then f i T else 0) := by
    apply thin_congr
    intro T ht
    rw [← sum_filter, show S.filter (· ∈ T) = T by ext i; simp; grind]
  rw [he, thin_sum, mul_sum]
  exact sum_congr rfl fun i hi => thin_hit hi _ _

lemma slope_eq {S : Finset ι} {t : ℝ} (ht : 0 < t)
    (f : Finset ι → ℝ) (g : ι → Finset ι → ℝ)
    (h : ∀ T ⊆ S, ∑ i ∈ T, (f T - f (T.erase i)) = ∑ i ∈ T, g i (T.erase i)) :
    slope S t f = ∑ i ∈ S, thin (S.erase i) t (g i) := by
  apply mul_left_cancel₀ ht.ne'
  have he := thin_congr (t := t) h
  rw [thin_balance, thin_balance] at he
  refine Eq.trans ?_ (he.trans ?_)
  · unfold slope
    congr 1
    exact sum_congr rfl fun i _ => thin_congr fun T hT => by
      rw [erase_insert (show i ∉ T from fun hm => notMem_erase _ _ (hT hm))]
  · congr 1
    exact sum_congr rfl fun i _ => thin_congr fun T hT => by
      rw [erase_insert (show i ∉ T from fun hm => notMem_erase _ _ (hT hm))]

lemma thin_jensen {S : Finset ι} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (f : Finset ι → ℝ) : (thin S t f)^2 ≤ thin S t (fun T => f T ^ 2) := by
  let c := thin S t f
  have he : thin S t (fun T => 2 * c * f T - c ^ 2) ≤ thin S t (fun T => f T ^ 2) :=
    thin_mono ht fun T _ => by nlinarith [sq_nonneg (f T - c)]
  rw [thin_sub, thin_mul, thin_const] at he
  unfold c at he
  linarith

end LongTails.Proofs.Rpcd

end
