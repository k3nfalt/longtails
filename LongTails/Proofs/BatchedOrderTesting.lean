import LongTails.Proofs.QuantileExecutionLowerBound

open MeasureTheory Finset

namespace LongTails.Proofs.BatchedOrderTesting

open QuantileOracleLowerBound

lemma randomized_test {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hq : ∀ i, 0 < q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) (n : ℕ) (t : (Fin n → ι) → ℝ)
    (ht : ∀ s, t s ∈ Set.Icc 0 1) :
    (∑ s, (∏ j, p (s j)) * t s) ^ 2 ≤
      (∑ s, (∏ j, q (s j)) * t s) * (1 + ∑ i, (p i - q i) ^ 2 / q i) ^ n := by
  let P := fun s : Fin n → ι => ∏ j, p (s j)
  let Q := fun s : Fin n → ι => ∏ j, q (s j)
  have hQ s : 0 < Q s := prod_pos (fun j _ => hq (s j))
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun s => P s * t s) (f := fun s => Q s * t s) (g := fun s => P s ^ 2 / Q s)
    (fun s _ => mul_nonneg (hQ s).le (ht s).1) (fun s _ => div_nonneg (sq_nonneg _) (hQ s).le)
    (fun s _ => by
      rw [show Q s * t s * (P s ^ 2 / Q s) = P s ^ 2 * t s by field_simp [(hQ s).ne'], mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (ht s).1 (sub_nonneg.mpr (ht s).2)]) (sq_nonneg _))
  have he : ∑ s, P s ^ 2 / Q s = (1 + ∑ i, (p i - q i) ^ 2 / q i) ^ n := by
    simp only [P, Q, ← prod_pow, ← prod_div_distrib]
    rw [product_weight_sum (fun i => p i ^ 2 / q i), chi_square_eq p q (fun i => (hq i).ne') hps hqs]
    ring
  rwa [he] at h

lemma inconsistent_test {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hq : ∀ i, 0 < q i) (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)
    (n : ℕ) (t : (Fin n → ι) → ℝ) (ht : ∀ s, t s ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hn : n * (∑ i, (p i - q i) ^ 2 / q i) ≤ Real.log (1 / (2 * δ))) :
    ¬ (1 - δ ≤ ∑ s, (∏ j, p (s j)) * t s ∧ (∑ s, (∏ j, q (s j)) * t s) ≤ δ) := by
  rintro ⟨ha, hb⟩
  let c := ∑ i, (p i - q i) ^ 2 / q i
  have hc : 0 ≤ c := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hq i).le)
  have h1 : (1 + c) ^ n ≤ Real.exp (n * c) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith) _ n
    linarith [Real.add_one_le_exp c]
  have h2 := Real.exp_le_exp.mpr hn
  rw [Real.exp_log (by positivity)] at h2
  have h3 : (∑ s, (∏ j, p (s j)) * t s) ^ 2 ≤ δ * (1 / (2 * δ)) :=
    (randomized_test p q hq hps hqs n t ht).trans (mul_le_mul hb (h1.trans h2)
      (pow_nonneg (by linarith) _) hδ.le)
  have he : δ * (1 / (2 * δ)) = 1 / 2 := by field_simp
  rw [he] at h3
  nlinarith [sq_nonneg ((∑ s, (∏ j, p (s j)) * t s) - 1)]

end LongTails.Proofs.BatchedOrderTesting
