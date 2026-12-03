import LongTails.Proofs.SeparableLogisticFiniteHorizon
import LongTails.Proofs.SeparableLogisticSparseHorizon
import LongTails.Proofs.SeparableLogisticAngles
import LongTails.Proofs.SeparableLogisticCriticalExecution
import LongTails.Proofs.SeparableLogisticInitialAccuracy
import LongTails.Proofs.SeparableLogisticUpperExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticUpperExecution
open LongTails.Proofs.SeparableLogisticAngles
open LongTails.Proofs.SeparableLogisticFiniteHorizon

namespace LongTails.Proofs.SeparableLogisticTuning

lemma positive_rate {p : Params} (D : Instance p) (hε : 0 < p.ε) (hγ : 0 < p.γ) :
    0 < rate p := by
  obtain ⟨hR,_⟩ := rows_scaled D hγ
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  unfold rate
  dsimp only
  split
  · norm_num
  next he =>
    have he' : p.ε < 1 := lt_of_lt_of_le (lt_of_not_ge he)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    split
    · have hL := Real.log_pos (show 1 < 1/p.ε by rw [lt_div_iff₀ hε]; linarith)
      positivity
    · split
      · positivity
      · split
        · split
          · dsimp only [criticalScale]; positivity
          next _ =>
            have hangle : 2*p.γ^2 < p.R^2 := by linarith
            have hb : 0 < 1-2*(p.γ/p.R)^2 := by
              rw [div_pow,sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
            have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_left 1 ((1-2*(p.γ/p.R)^2)*Real.log (2/p.ε)))
            positivity
        · split
          · have hm : 0 < min (1/2 : ℝ) ((p.n : ℝ)*p.ε/2) := lt_min (by norm_num) (by positivity)
            apply div_pos (mul_pos _ hn) (sq_pos_of_pos hR)
            exact lt_of_lt_of_le (div_pos (by norm_num) hm) (le_max_left _ _)
          · split
            · have hm : 0 < min (1/2 : ℝ) ((p.n : ℝ)*p.ε/2) := lt_min (by norm_num) (by positivity)
              apply div_pos (mul_pos _ hn) (sq_pos_of_pos hR)
              exact lt_of_lt_of_le (div_pos (by norm_num) hm) (le_max_left _ _)
            · exact rate_pos D hε hγ

lemma accuracy {p : Params} (D : Instance p) (hε : 0 < p.ε) (hγ : 0 < p.γ) :
    let T := count (p.γ/(2*p.R)) (min (1/2) ((p.n : ℝ)*p.ε/2)) p.n p.n
    let K := if Real.log 2 ≤ p.ε then 0 else if p.R^2 ≤ 2*p.γ^2 then 1
      else if Real.log 2-p.ε ≤ 1/32 then ⌈1024*(p.R/p.γ)^2*(Real.log 2-p.ε)⌉₊
      else if 7*p.R ≤ 10*p.γ then
        let β := 1-2*(p.γ/p.R)^2
        ⌈2^24*β*min (p.n : ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)⌉₊+6 else
      min (sparseCount (4*(p.R/p.γ)^2) p.n p.ε) (min T ⌈2144*(p.R/p.γ)^2 * min (max (p.n : ℝ) (1/Real.sqrt p.ε)) (Real.log (2/p.ε)/p.ε)⌉₊)
    loss D.val ((stoppedStep D.val (rate p))^[K] 0) ≤ p.ε := by
  dsimp only
  by_cases he : Real.log 2 ≤ p.ε
  · simp [he,loss_zero]
  have he' : p.ε < 1 := lt_of_lt_of_le (lt_of_not_ge he)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  simp only [rate,ite_eq_right he]
  split
  next h =>
    apply stopped_reaches _ _ (m := 1) le_rfl
    simpa only [Function.iterate_one] using one_call D hε he' hγ h
  next h =>
    split
    next hd =>
      have hh := SeparableLogisticInitialAccuracy.near_horizon D hγ (lt_of_not_ge he) hd
      exact stopped_reaches _ _ le_rfl hh
    next hd =>
      split
      next hg =>
        obtain ⟨hR,_⟩ := rows_scaled D hγ
        let β := 1-2*(p.γ/p.R)^2
        have hb : 0 ≤ β := by
          dsimp only [β]; rw [div_pow,sub_nonneg,← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
        split
        next hn =>
          rw [min_eq_left hn]
          obtain ⟨j,hj,hgood⟩ := SeparableLogisticCriticalExecution.tuned D hR hγ hε he' hg (lt_of_not_ge h)
          have hcnt : ⌈4*(p.n : ℝ)*β⌉₊ ≤ ⌈2^24*β*(p.n : ℝ)⌉₊ := Nat.ceil_mono
            (by nlinarith only [mul_nonneg (show 0 ≤ (p.n:ℝ) by positivity) hb])
          apply stopped_reaches _ _ _ hgood
          change j ≤ ⌈4*(p.n:ℝ)*β⌉₊+4+2 at hj
          change j ≤ ⌈2^24*β*(p.n:ℝ)⌉₊+6
          omega
        next hn =>
          rw [min_eq_right (le_of_not_ge hn)]
          obtain ⟨j,hj,hgood⟩ := SeparableLogisticCriticalExecution.angular D hR hγ hε he' hg (lt_of_not_ge h)
          apply stopped_reaches _ _ _ hgood
          rw [← mul_div_assoc]
          exact hj.trans (by omega)
      next hg =>
        split
        next hS =>
          rw [min_eq_left hS]
          obtain ⟨j,hj,hgood⟩ := SeparableLogisticSparseHorizon.reaches D hγ hε
          exact stopped_reaches _ _ hj.le hgood
        next hS =>
          rw [min_eq_right (le_of_not_ge hS)]
          split
          next hT =>
            rw [min_eq_left hT]
            obtain ⟨j,hj,hgood⟩ := reaches D hγ hε
            exact stopped_reaches _ _ hj.le hgood
          next hT =>
            rw [min_eq_right (le_of_not_ge hT)]
            simpa only [ite_eq_right he] using succeeds D hε hγ

end LongTails.Proofs.SeparableLogisticTuning
