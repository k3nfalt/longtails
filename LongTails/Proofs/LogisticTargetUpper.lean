import LongTails.Proofs.LogisticTargetExecution
import LongTails.Proofs.LogisticTargetMisses

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.LogisticTargetDistance
open LongTails.Algorithms.LogisticTargetLoss

namespace LongTails.Proofs.LogisticTargetLoss

lemma low_hit (p : Params) (hp : spec.valid p) (room : 1/Real.sqrt p.ε ≤ (p.n : ℝ)) (I : Instance p) :
    let κ := (p.R / p.γ)^2
    let Δ := Real.log 2 - p.ε
    let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
    0 < lowStep p ∧ loss I.val ((stoppedStep I.val (lowStep p))^[⌈2^17*κ*Δ*M⌉₊] 0) ≤ p.ε := by
  intro κ Δ M
  obtain ⟨n5, _, ep, eu, gp, _⟩ := hp
  have rp := radius_pos I gp
  have hn : 5 ≤ (p.n : ℝ) := by exact_mod_cast n5
  have e1 : p.ε < 1 := by linarith only [eu, Real.log_two_lt_d9]
  let l := Real.log (2/p.ε)
  have lp : 0 < l := Real.log_pos (by rw [lt_div_iff₀ ep]; linarith)
  have m1 : 1 ≤ M := le_min (by linarith) ((le_div_iff₀ ep).mpr (by
    simpa using eu.le.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ ep).mpr (by linarith)))))
  have small : 0 ≤ κ*Δ := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr eu.le)
  have large : 0 ≤ κ*M := mul_nonneg (sq_nonneg _) (zero_le_one.trans m1)
  by_cases near : Δ ≤ 1/32
  · have hs : lowStep p = 1/8/p.R^2 := ite_eq_left near
    rw [hs]
    obtain ⟨j, hj, good⟩ := LogisticTargetDistance.near I gp eu near
    refine ⟨by positivity, stopped_reaches _ _ (hj.trans (Nat.ceil_mono ?_)) good⟩
    change 256*κ*Δ ≤ 2^17*κ*Δ*M
    nlinarith only [small, le_mul_of_one_le_right small m1]
  have far := lt_of_not_ge near
  have enough : 2144*κ*M ≤ 2^17*κ*Δ*M := by
    nlinarith only [large, mul_le_mul_of_nonneg_right far.le large]
  by_cases few : (p.n : ℝ) ≤ l/p.ε
  · have hs : lowStep p = p.n/p.R^2 := (ite_eq_right near).trans (ite_eq_left few)
    rw [hs]
    obtain ⟨j, hj, good⟩ := descent I gp ep hn le_rfl room
    have hM : M = p.n := min_eq_left few
    refine ⟨by positivity, stopped_reaches _ _ (hj.trans (Nat.ceil_mono ?_)) good⟩
    rw [hM] at enough ⊢; exact enough
  · have hs : lowStep p = 2*l/p.R^2 := (ite_eq_right near).trans (ite_eq_right few)
    rw [hs]
    obtain ⟨j, hj, good⟩ := coarse I gp ep e1
    have hM : M = l/p.ε := min_eq_right (le_of_not_ge few)
    refine ⟨by positivity, stopped_reaches _ _ (hj.trans (Nat.ceil_mono (le_trans ?_ enough))) good⟩
    change 2*κ*l/p.ε ≤ _
    rw [hM] at large ⊢
    calc
      _ = 2*(κ*(l/p.ε)) := by ring
      _ ≤ _ := by linarith only [large]

lemma high_hit {p : Params} (I : Instance p) (ep : 0 < p.ε) (gp : 0 < p.γ) (n5 : 5 ≤ (p.n : ℕ))
    (hn : (p.n : ℝ) ≤ 1/Real.sqrt p.ε) :
    0 < fineStep p ∧ loss I.val ((stoppedStep I.val (fineStep p))^[
      ⌈2144*(p.R/p.γ)^2*(1/Real.sqrt p.ε)⌉₊] 0) ≤ p.ε := by
  have rp := radius_pos I gp
  obtain ⟨j, hj, good⟩ := descent I gp ep (by exact_mod_cast n5) hn le_rfl
  have root := Real.sqrt_pos.mpr ep
  exact ⟨by unfold fineStep; positivity, stopped_reaches _ _ hj good⟩

end LongTails.Proofs.LogisticTargetLoss
