import LongTails.Proofs.LogisticTargetExecution
import LongTails.Proofs.SeparableLogisticLowerExecution
import Mathlib.Analysis.Complex.ExponentialBounds

open Real
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma logs {ε : ℝ} (hp : 0 < ε) (he : ε < log 2) : 1 ≤ log (2/ε) ∧ ε < 1 := by
  have h₀ : ε < 7/10 := he.trans (by linarith only [log_two_lt_d9])
  have h₁ : exp 1 < 11/4 := by linarith only [exp_one_lt_d9]
  constructor
  · rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right h₁.le hp.le, h₀]
  · linarith

lemma bounded_size {n ε : ℝ} (he : 0 < ε) (hh : n ≤ 512 ∨ 1/512 ≤ ε) :
    min n (log (2/ε)/ε) ≤ 8192 := by
  rcases hh with h | h
  · exact (min_le_left _ _).trans (h.trans (by norm_num))
  apply (min_le_right _ _).trans ((div_le_iff₀ he).mpr _)
  have hz : 2/ε ≤ (2:ℝ)^10 := (div_le_iff₀ he).mpr (by linarith only [h])
  have H := log_le_log (by positivity) hz
  rw [log_pow] at H
  linarith only [H, h, log_two_lt_d9]

lemma practical {p : Params} (hp : spec.valid p)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    let κ := (p.R/p.γ)^2
    let Δ := log 2 - p.ε
    let M := min (p.n : ℝ) (log (2/p.ε)/p.ε)
    t ≤ ⌊κ*Δ*M/2^42⌋₊ →
      ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨n5, hc, ep, eu, gp, gR⟩ := hp
  have rp := gp.trans_le gR
  intro κ Δ M ht
  change 64 ≤ κ at hc
  have d0 : 0 ≤ Δ := sub_nonneg.mpr eu.le
  have d1 : Δ ≤ 1 := by dsimp only [Δ]; linarith only [log_two_lt_d9, ep]
  have mp : 0 ≤ M := le_min (by positivity)
    (div_nonneg (zero_le_one.trans (logs ep eu).1) ep.le)
  have hr : p.γ/p.R ≤ 1/8 := by
    have h : 8 ≤ p.R/p.γ := le_of_sq_le_sq (by linarith only [hc]) (div_pos rp gp).le
    have h := (le_div_iff₀ gp).mp h
    exact (div_le_iff₀ rp).mpr (by linarith only [h])
  by_cases rare : 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512
  · obtain ⟨D, hD⟩ := SeparableLogisticHardInstance.exists_hard p rare.1 ep rare.2 rp gp hr
    refine ⟨D, hD η hη t ?_⟩
    have h : t ≤ ⌊κ*M/2^35⌋₊ := ht.trans (Nat.floor_mono (by
      have h := mul_le_mul_of_nonneg_right d1 (mul_nonneg (sq_nonneg (p.R/p.γ)) mp)
      change Δ*(κ*M) ≤ 1*(κ*M) at h
      have h0 : 0 ≤ κ*M := mul_nonneg (sq_nonneg _) mp
      nlinarith only [h, h0]))
    have h := h.trans (SeparableLogisticLowerExecution.profile_floor (by positivity) ep rare.2 rp gp)
    have hL : 0 ≤ log (1/(16*p.ε)) := log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; linarith only [rare.2])
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le
      (div_nonneg (le_min (by positivity) (div_nonneg hL ep.le)) (by positivity)))
  have hM : M ≤ 8192 := bounded_size ep (by
    by_cases hs : 512 ≤ (p.n : ℕ)
    · exact Or.inr (le_of_not_ge fun h => rare ⟨hs, h⟩)
    · exact Or.inl (by exact_mod_cast (le_of_not_ge hs)))
  have kd : 0 ≤ κ*Δ := mul_nonneg (sq_nonneg _) d0
  apply SeparableLogisticCoarseInstance.exists_coarse p (by omega) gp rp hr eu ep η hη t
  apply ((Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))).trans
  change κ*Δ*M/2^42 ≤ Δ*κ/1048576
  nlinarith only [mul_le_mul_of_nonneg_left hM kd, kd]

lemma precision {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ))
    (fine : (p.n : ℝ) < 1/sqrt p.ε) :
    let H := 1/sqrt p.ε
    1 ≤ log H ∧ p.ε ≤ 1/25 ∧ (p.n : ℝ) ≤ log (2/p.ε)/p.ε := by
  intro H
  have hn : 5 ≤ (p.n : ℝ) := by exact_mod_cast n5
  have hp : 0 < H := by dsimp [H]; positivity
  have hs : p.ε*H^2=1 := by dsimp [H]; rw [div_pow, one_pow, sq_sqrt ep.le]; field_simp
  change (p.n : ℝ) < H at fine
  have h5 : 5 ≤ H := hn.trans fine.le
  have ε5 : p.ε ≤ 1/25 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : 0 ≤ (5:ℝ)) h5 2) ep.le]
  have hl : 1 ≤ log (2/p.ε) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans ((le_div_iff₀ ep).mpr (by linarith)))
  refine ⟨(le_log_iff_exp_le hp).mpr (exp_one_lt_three.le.trans (by linarith)), ε5,
    (le_div_iff₀ ep).mpr ?_⟩
  have hh : H ≤ H^2 := by nlinarith only [h5, sq_nonneg (H-1)]
  nlinarith only [hl,hs,mul_le_mul_of_nonneg_right (fine.le.trans hh) ep.le]

end LongTails.Proofs.LogisticTargetLoss
