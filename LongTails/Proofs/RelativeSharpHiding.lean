import LongTails.Proofs.EscapeChainFamily
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped RealInnerProductSpace
open MeasureTheory

namespace LongTails.Proofs.RelativeSharpHiding

open EscapeChainFamily

variable {d n b : ℕ}

abbrev Test (n : ℕ) := (Fin n → Fin n) × Fin n × Fin n

lemma size (hn : 0 < n) {s : ℝ} (hs : 8 * ((n:ℝ) + 1) ^ 2 ≤ s) :
    (Fintype.card (Test n) : ℝ) * (2 * Real.exp (-s)) ≤ 1 / 2 := by
  have h1 : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
  have h2 : (Fintype.card (Test n) : ℝ) = (n:ℝ) ^ n * ((n:ℝ) * n) := by
    simp [Test]
  rw [h2]
  have h3 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n)
    (mul_self_le_mul_self (Nat.cast_nonneg _) h1) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * Real.exp (-s))).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  have ht : 4 ≤ Real.exp (s - ((n:ℝ) * n + (n + n))) := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.add_one_le_exp (s - ((n:ℝ) * n + (n + n)))]
  rw [show (n:ℝ) * n + (n + n) + -s = -(s - ((n:ℝ) * n + (n + n))) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

lemma average (hnb : n * b ≤ d) (hn : 0 < n) (hb : 0 < b)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hs : 8 * ((n:ℝ) + 1) ^ 2 ≤ δ ^ 2 * b / 2)
    (X : Test n → Hid n b → EuclideanSpace ℝ (Fin d))
    (hx : ∀ r θ σ, X r (θ.1, Function.update θ.2 (θ.1 r.2.2) σ) = X r θ)
    (loss : Hid n b → ℝ) (hl : ∀ θ, 0 ≤ loss θ)
    (hh : ∀ θ, (∀ r : Test n, ‖X r θ‖ ≤ 1 → |⟪dirOf hnb θ r.2.2, X r θ⟫| < δ) →
      4 * ε ≤ loss θ) :
    2 * ε * Fintype.card (Hid n b) ≤ ∑ θ, loss θ := by
  classical
  let bad := fun (r : Test n) (θ : Hid n b) =>
    if δ ≤ |⟪dirOf hnb θ r.2.2, X r θ⟫| ∧ ‖X r θ‖ ≤ 1 then (1:ℝ) else 0
  have h0 (r θ) : 0 ≤ bad r θ := by unfold bad; split <;> norm_num
  have hav : ∑ θ, ∑ r, bad r θ ≤ (Fintype.card (Hid n b) : ℝ) / 2 := by
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (s := Finset.univ) fun r _ =>
      hoeffding hnb hb r.2.2 (X r) (hx r) hδ (show (0:ℝ) < 1 by norm_num)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_pow, mul_one, mul_left_comm]
    nlinarith [mul_le_mul_of_nonneg_left (size hn hs)
      (Nat.cast_nonneg (Fintype.card (Hid n b)) : (0:ℝ) ≤ _)]
  have hp (θ : Hid n b) : 4 * ε - 4 * ε * ∑ r, bad r θ ≤ loss θ := by
    by_cases h : ∀ r : Test n, ‖X r θ‖ ≤ 1 → |⟪dirOf hnb θ r.2.2, X r θ⟫| < δ
    · exact (sub_le_self _ (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun r _ => h0 r θ))).trans (hh θ h)
    push Not at h
    obtain ⟨r, hr, hr'⟩ := h
    have h1 : 1 ≤ ∑ j, bad j θ := by
      apply le_trans _ (Finset.single_le_sum (f := fun j => bad j θ)
        (fun j _ => h0 j θ) (Finset.mem_univ r))
      simp [bad, hr, hr']
    nlinarith [hl θ]
  have h := Finset.sum_le_sum (s := Finset.univ) fun θ _ => hp θ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h
  nlinarith [mul_le_mul_of_nonneg_left hav hε.le]

lemma failure {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [Nonempty H]
    (P : ProbabilityMeasure Ω) (loss : H → Ω → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ ω, 2 * ε * Fintype.card H ≤ ∑ θ, loss θ ω) :
    ∃ θ, ¬ (Integrable (loss θ) (P : Measure Ω) ∧ (∫ ω, loss θ ω ∂(P : Measure Ω)) ≤ ε) := by
  by_contra hc
  push Not at hc
  have hi (θ : H) : Integrable (loss θ) (P : Measure Ω) := by
    exact (hc θ).1
  have hsum := integral_mono (integrable_const _)
    (integrable_finsetSum Finset.univ fun θ _ => hi θ) h
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun θ _ => hi θ] at hsum
  have hu := Finset.sum_le_sum (s := Finset.univ) fun θ _ => (hc θ).2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have hp : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  nlinarith

end LongTails.Proofs.RelativeSharpHiding
