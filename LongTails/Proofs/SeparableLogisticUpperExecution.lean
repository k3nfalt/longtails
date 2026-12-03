import LongTails.Algorithms.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticStableTail

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticStableTail

namespace LongTails.Proofs.SeparableLogisticUpperExecution

lemma m_scale {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    n / min (1/2) (n*ε/2) = 2*max n (1/ε) := by
  by_cases h : 1 ≤ n*ε
  · rw [min_eq_left (by linarith), max_eq_left ((div_le_iff₀ hε).mpr h)]
    ring
  · rw [min_eq_right (by linarith), max_eq_right ((le_div_iff₀ hε).mpr (le_of_not_ge h))]
    field_simp

lemma rate_pos {p : Params} (D : Instance p) (hε : 0 < p.ε) (hγ : 0 < p.γ) :
    0 < standardRate p := by
  obtain ⟨hR,_⟩ := rows_scaled D hγ
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  unfold standardRate
  split
  · norm_num
  next he =>
    have he' : p.ε < 1 := lt_of_lt_of_le (lt_of_not_ge he)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    have hL : 0 < Real.log (2/p.ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    split
    · exact div_pos (hn.trans_le (le_max_left _ _)) (sq_pos_of_pos hR)
    · positivity

lemma succeeds {p : Params} (D : Instance p) (hε : 0 < p.ε) (hγ : 0 < p.γ) :
    let T := if Real.log 2 ≤ p.ε then 0 else
      ⌈2144*(p.R/p.γ)^2 * min (max (p.n : ℝ) (1/Real.sqrt p.ε)) (Real.log (2/p.ε)/p.ε)⌉₊
    loss D.val ((stoppedStep D.val (standardRate p))^[T] 0) ≤ p.ε := by
  obtain ⟨hR,_⟩ := rows_scaled D hγ
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  by_cases he : Real.log 2 ≤ p.ε
  · simp [he, loss_zero]
  have he' : p.ε < 1 := lt_of_lt_of_le (lt_of_not_ge he)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  dsimp only
  rw [ite_eq_right he, standardRate, ite_eq_right he]
  by_cases h : max (p.n : ℝ) (1/Real.sqrt p.ε) ≤ Real.log (2/p.ε)/p.ε
  · rw [ite_eq_left h, min_eq_left h]
    obtain ⟨j,hj,hgood⟩ := stable_horizon D hγ hε
    exact stopped_reaches _ _ hj hgood
  · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]
    obtain ⟨j,hj,hgood⟩ := comparator_horizon D hε he' hγ
    apply stopped_reaches _ _ (m := j) _ hgood
    apply hj.le.trans
    apply Nat.ceil_mono
    have hL : 0 < Real.log (2/p.ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    calc
      _ = 8*(p.R/p.γ)^2*(Real.log (2/p.ε)/p.ε) := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (p.R/p.γ)) (div_pos hL hε).le]

end LongTails.Proofs.SeparableLogisticUpperExecution
