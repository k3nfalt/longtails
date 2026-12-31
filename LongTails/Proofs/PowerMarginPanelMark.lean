import LongTails.Proofs.PowerMarginPanelParts
import LongTails.Proofs.PowerMarginOrbitFund

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open DuelingBinaryTesting

noncomputable def mark (δ : ℝ) (m : ℕ) :=
  if m = 0 then 0 else min 1 (δ^2*(2^18)^m)

lemma mark_mem (δ : ℝ) (m : ℕ) : mark δ m ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨by positivity,min_le_left _ _⟩

lemma mark_paid (δ : ℝ) (J : Finset (Fin k)) :
    mark δ J.card * exp J.card ≤ weight δ J := by
  by_cases h : J = ∅
  · simp [h,mark,weight]
  rw [weight,ite_eq_right h,mark,ite_eq_right (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  have ht : (2:ℝ)^18 * exp 1 ≤ 2^20 := by linarith [exp_one_lt_d9]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
  rw [←mul_one (J.card:ℝ),exp_nat_mul,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)

lemma mark_limit {m : ℕ} {δ : ℝ} (h : δ ≤ 1/4) (hm : mark δ m < 1) :
    δ * 3^(2*m) ≤ 1/4 ∧ 8*(δ*3^(2*m))^2 ≤ 8*δ^2 + mark δ m := by
  by_cases hz : m = 0
  · simpa [hz,mark] using h
  rw [mark,ite_eq_right hz,min_lt_iff] at hm
  have hc := hm.resolve_left (by norm_num)
  have he : (16:ℝ) * (3^(2*m))^2 ≤ (2^18)^m := by
    rw [pow_mul,←pow_mul, mul_comm m, pow_mul]
    have ht : (16:ℝ) ≤ 16^m := le_self_pow₀ (by norm_num) hz
    apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hl : 16*(δ*3^(2*m))^2 ≤ δ^2*(2^18)^m := by
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  rw [mark,ite_eq_right hz,min_eq_right hc.le]
  constructor <;> nlinarith [sq_nonneg (δ*3^(2*m))]

end LongTails.Proofs.PowerMarginPanel
