import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

namespace LongTails.Proofs.MarkovOmission

open Finset
open scoped Classical

variable {M s : ℕ}

def misses (a : Fin M → ℝ) (h : ℝ) (z : Fin s → Fin M) : Prop :=
  ∀ i, |a (z i)| ≤ h

lemma missed_count (a : Fin M → ℝ) (h : ℝ) :
    Fintype.card {z : Fin s → Fin M // misses a h z} =
      (univ.filter (fun i => |a i| ≤ h)).card ^ s := by
  let e : {z : Fin s → Fin M // misses a h z} ≃
      (Fin s → ↥(univ.filter (fun i => |a i| ≤ h))) :=
    { toFun := fun z i => ⟨z.val i, mem_filter.mpr ⟨mem_univ _, z.property i⟩⟩
      invFun := fun z => ⟨fun i => (z i).val, fun i => (mem_filter.mp (z i).property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma many_large (a : Fin M → ℝ) (B h : ℝ) (hh : 0 ≤ h) (ha : ∑ i, (a i)^2 ≤ B^2)
    (ht : (M : ℝ)*h + Real.sqrt M / 16 ≤ ∑ i, |a i|) :
    (M : ℝ) ≤ 256 * B^2 * (univ.filter (fun i => h < |a i|)).card := by
  let S := univ.filter (fun i => h < |a i|)
  have hsum : Real.sqrt M / 16 ≤ ∑ i ∈ S, |a i| := by
    have hb : ∑ i, |a i| ≤ ∑ i, (h + if h < |a i| then |a i| else 0) := by
      apply sum_le_sum
      intro i _
      split <;> linarith
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_filter] at hb
    dsimp [S]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |a i|)
  simp [sq_abs] at hcs
  have hsub := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => sq_nonneg (a i))).trans ha
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  change (M : ℝ) ≤ 256 * B^2 * S.card
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg S.card)]

lemma decay (p C : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ C) (h : 1 ≤ C * (1-p)) (s : ℕ) :
    (s : ℝ) * p^s ≤ C := by
  have hp1 : p ≤ 1 := by
    by_contra! hg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (show 1-p ≤ 0 by linarith)]
  induction s with
  | zero => simpa
  | succ s ih =>
    rw [Nat.cast_succ, pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih hp
    have h2 := pow_le_one₀ hp hp1 (n := s+1)
    rw [pow_succ] at h2
    nlinarith

lemma rare_miss (a : Fin M → ℝ) (B h : ℝ) (hM : 0 < M) (hh : 0 ≤ h)
    (ha : ∑ i, (a i)^2 ≤ B^2)
    (ht : (M : ℝ)*h + Real.sqrt M / 16 ≤ ∑ i, |a i|) :
    (s : ℝ) * Fintype.card {z : Fin s → Fin M // misses a h z} ≤
      256 * B^2 * Fintype.card (Fin s → Fin M) := by
  rw [missed_count, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  let k := (univ.filter (fun i => |a i| ≤ h)).card
  have hm : (0 : ℝ) < M := by positivity
  have hc : 1 ≤ 256 * B^2 * (1 - (k : ℝ) / M) := by
    have he : (k : ℝ) + (univ.filter (fun i => h < |a i|)).card = M := by
      exact_mod_cast (show k + (univ.filter (fun i => h < |a i|)).card = M by
        simpa [k] using card_filter_add_card_filter_not (s := univ) (fun i => |a i| ≤ h))
    field_simp
    nlinarith [many_large a B h hh ha ht, congrArg (fun x : ℝ => 256*B^2*x) he]
  have hdec := decay ((k : ℝ) / M) (256 * B^2) (by positivity) (by positivity) hc s
  rw [div_pow, ← mul_div_assoc] at hdec
  exact (div_le_iff₀ (by positivity)).mp hdec

end LongTails.Proofs.MarkovOmission
