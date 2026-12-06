import LongTails.Proofs.SeparableLogisticDimer.Comparison
import LongTails.Proofs.SeparableLogisticDimer.PairThreshold

namespace LongTails.Proofs.SeparableLogisticDimer

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real

lemma matchedPowers (p : Params) (hn : 5 ≤ (p.n : ℕ)) (he : 0 < p.ε)
    (hr : 0 < p.R) (hg : 0 < p.γ) (hp : (p.n : ℝ)^2 * p.ε < 1)
    (hc : 3 ≤ (p.R / p.γ)^2) (hH : (p.R / p.γ)^2 ≤ 1 / sqrt p.ε)
    (hs : 25 ≤ (p.n : ℕ) ∨ (p.R / p.γ)^2 ≤ 16/5 ∨ 6 ≤ (p.R / p.γ)^2) :
    log (1 + (SeparableLogisticLossGD.budget p (0 : Fin 1) : ℝ)) ≤
      10^10 * log (1 + (SeparableLogisticLossGDLowerBound.budget p (0 : Fin 1) : ℝ)) := by
  have ld : 0 ≤ log (1 + (SeparableLogisticLossGDLowerBound.budget p (0 : Fin 1) : ℝ)) :=
    log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (SeparableLogisticLossGDLowerBound.budget p (0 : Fin 1)); linarith)
  rcases le_total ((p.R / p.γ)^2) (16/5) with hlo | hmid
  · exact (Pair.threshold p hn he hp hc hlo).trans (mul_le_mul_of_nonneg_right (by norm_num) ld)
  rcases le_total 64 ((p.R / p.γ)^2) with hhi | h64
  · exact power p hn he hr hg hp hhi hH
  rcases hs with hn' | h' | hc'
  · exact (Pair.comparison p hr hg he hn hp hmid h64 (Or.inl hn')).trans (mul_le_mul_of_nonneg_right (by norm_num) ld)
  · exact (Pair.threshold p hn he hp hc h').trans (mul_le_mul_of_nonneg_right (by norm_num) ld)
  · exact (Pair.comparison p hr hg he hn hp hmid h64 (Or.inr hc')).trans (mul_le_mul_of_nonneg_right (by norm_num) ld)

lemma boundedMarginRatio (p : Params) (hn : 5 ≤ (p.n : ℕ)) (he : 0 < p.ε)
    (hr : 0 < p.R) (hg : 0 < p.γ) (hp : (p.n : ℝ)^2 * p.ε < 1)
    (hc : 3 ≤ (p.R / p.γ)^2) (hC : (p.R / p.γ)^2 ≤ 64) :
    let c := (p.R / p.γ)^2
    let S := log (1 / ((p.n : ℝ) * p.ε)) / 12
    let U : ℝ := SeparableLogisticLossGD.budget p (0 : Fin 1)
    let D : ℝ := SeparableLogisticLossGDLowerBound.budget p (0 : Fin 1)
    1 + U ≤ exp 20000 * (1 + D) * (1 + S)^c := by
  intro c S U D
  have d0 : 0 ≤ D := Nat.cast_nonneg _
  have np : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have n1 : 1 ≤ (p.n : ℝ) := by exact_mod_cast (show 1 ≤ (p.n : ℕ) by omega)
  have ne : (p.n : ℝ) * p.ε ≤ 1 := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right (show (p.n : ℝ) ≤ (p.n : ℝ)^2 by nlinarith only [n1, sq_nonneg ((p.n : ℝ)-1)]) he.le]
  have s0 : 0 ≤ S := div_nonneg (log_nonneg ((one_le_div (mul_pos np he)).mpr ne)) (by norm_num)
  have s1 : 0 < 1 + S := by linarith only [s0]
  have dp : 0 < 1 + D := by linarith only [d0]
  have r := Pair.upperPrice p hn he hp (by linarith only [hc]) hC
  change log (1 + U) ≤ 1000 + log (p.n : ℝ) + c * log (1 + S) at r
  have f := Sample.sampleLog he hr hg hc hp
  change log (p.n : ℝ) ≤ 18000 * log 2 + log (2 + D) at f
  have inc := log_le_log (by linarith only [d0] : 0 < 2 + D)
    (show 2 + D ≤ 2*(1+D) by linarith only [d0])
  rw [log_mul (by norm_num) dp.ne'] at inc
  apply (log_le_log_iff (by have : 0 ≤ U := Nat.cast_nonneg _; linarith) (by positivity)).mp
  rw [log_mul (by positivity) (rpow_pos_of_pos s1 c).ne', log_mul (exp_pos _).ne' dp.ne', log_exp, log_rpow s1]
  linarith only [r, f, inc, log_two_lt_d9]

lemma sampleDominated (p : Params) (hn : 5 ≤ (p.n : ℕ)) (he : 0 < p.ε)
    (hr : 0 < p.R) (hg : 0 < p.γ) (hp : (p.n : ℝ)^2 * p.ε < 1) :
    let n : ℝ := p.n
    let c := (p.R / p.γ)^2
    let B := max 2 (1 + log (2^18 * c^2 / p.ε) / c)
    3 ≤ c → (exp 3 * B)^c ≤ n*c →
      ⌊n*c/2^18000⌋₊ ≤ SeparableLogisticLossGDLowerBound.budget p (0 : Fin 1) ∧
      (SeparableLogisticLossGD.budget p (0 : Fin 1) : ℝ) ≤ 2^40*n*c := by
  intro n c B hc hz
  have nr : 5 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have ne : n*p.ε ≤ 1 := by
    change n^2*p.ε < 1 at hp
    nlinarith only [hp, mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr, sq_nonneg (n-1)]) he.le]
  have mx : n ≤ 2*c/p.ε := (le_div_iff₀ he).mpr (by linarith only [ne,hc])
  have cost := SampleTransition.envelope (p:=p) he (by linarith only [hc] : 1≤c)
  change _ ≤ 2^38*(1+n*c+(exp 3 * max 2 (1+log (131072*(max n (2*c/p.ε))*c)/c))^c) at cost
  rw [max_eq_right mx,show 131072*(2*c/p.ε)*c=2^18*c^2/p.ε by ring] at cost
  change _ ≤ 2^38*(1+n*c+(exp 3 * B)^c) at cost
  refine ⟨Sample.productFloor he hr hg hc hn hp, ?_⟩
  have nc : 1 ≤ n*c := one_le_mul_of_one_le_of_one_le (by linarith only [nr]) (by linarith only [hc])
  norm_num at cost ⊢
  nlinarith only [cost,hz,nc]

lemma boundedBox (p : Params) (hn : 5 ≤ (p.n : ℕ)) (hN : (p.n : ℕ) ≤ 24)
    (he : 0 < p.ε) (hp : (p.n : ℝ)^2 * p.ε < 1) (hc : 1 ≤ (p.R / p.γ)^2)
    (hC : (p.R / p.γ)^2 ≤ 6) :
    let S := log (1 / ((p.n : ℝ) * p.ε)) / 12
    1 + (SeparableLogisticLossGD.budget p (0 : Fin 1) : ℝ) ≤ 24 * exp 1000 * (1 + S)^6 := by
  intro S
  have n1 : 1 ≤ (p.n : ℝ) := by exact_mod_cast (show 1 ≤ (p.n : ℕ) by omega)
  have np := zero_lt_one.trans_le n1
  have n24 : (p.n : ℝ) ≤ 24 := by exact_mod_cast hN
  have ne : (p.n : ℝ) * p.ε ≤ 1 := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right (show (p.n : ℝ) ≤ (p.n : ℝ)^2 by nlinarith only [n1, sq_nonneg ((p.n : ℝ)-1)]) he.le]
  have s0 : 0 ≤ S := div_nonneg (log_nonneg ((one_le_div (mul_pos np he)).mpr ne)) (by norm_num)
  have ls := log_nonneg (show 1 ≤ 1 + S by linarith only [s0])
  have h := Pair.upperPrice p hn he hp hc (hC.trans (by norm_num))
  change log _ ≤ 1000 + log (p.n : ℝ) + (p.R/p.γ)^2 * log (1 + S) at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp, log_pow]
  norm_num only [Nat.cast_ofNat] at *
  linarith only [h, log_le_log np n24, mul_le_mul_of_nonneg_right hC ls]

end LongTails.Proofs.SeparableLogisticDimer
