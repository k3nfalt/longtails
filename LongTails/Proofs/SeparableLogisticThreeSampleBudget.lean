import LongTails.Proofs.SeparableLogisticThreeSampleCompact
import LongTails.Proofs.SeparableLogisticThreeSampleHard
import LongTails.Proofs.SeparableLogisticVariableDepth
import LongTails.Algorithms.SeparableLogisticThreeSampleRate

namespace LongTails.Proofs.SeparableLogisticThreeSampleBudget

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticThreeSampleRate
open SeparableLogisticExecution

lemma hard {p : Params} (I : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<Real.log 2) (hn : (p.n:ℕ)=3) (hc : 33/4+1/10^6≤(p.R/p.γ)^2)
    (large : 16384≤Real.log (1/p.ε))
    (room : 2*Real.log ((p.R/p.γ)^2)+Real.log (Real.log (1/p.ε))+320≤Real.log (1/p.ε))
    {η : ℝ} (hp : 0<η) (T : ℕ) :
    let c := (p.R/p.γ)^2
    let L := Real.log (1/p.ε)
    let S := L-2*Real.log c-Real.log L
    T≤⌊c^2*min L (256*S)/2^80⌋₊ →
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0) := by
  intro c L S cap
  have cp : 0<c := by linarith only [hc]
  have sp : 320≤S := by dsimp only [S];linarith only [room]
  have lp : 0<L := by linarith only [large]
  have pos : 0≤min L (256*S) := le_min lp.le (by linarith only [sp])
  have cost : (T:ℝ)≤c^2*min L (256*S)/2^80 :=
    (Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  by_cases big : 10^9≤c
  · let D := max 16384 S
    have ⟨deep,dl,budget⟩ := SeparableLogisticVariableDepth.room (show 1≤c by linarith only [hc]) large sp
    have compare := min_le_right L (256*S)
    have dur : (T:ℝ)≤c^2*D/2^40 := by
      nlinarith only [cost,mul_le_mul_of_nonneg_left compare (sq_nonneg c),
        mul_le_mul_of_nonneg_left (show S≤D from le_max_right ..) (sq_nonneg c),
        mul_nonneg (sq_nonneg c) (show 0≤S by linarith only [sp])]
    let g := p.γ/p.R
    let B := η*p.R^2/3
    have u : p.R*g=p.γ := by dsimp only [g];field_simp
    have norm : c*g^2=1 := by dsimp only [c,g];field_simp
    have ε : p.ε=Real.exp (-L) := by dsimp only [L];rw [one_div,Real.log_inv,neg_neg,Real.exp_log ep]
    obtain ⟨D',fail⟩ := SeparableLogisticThreeSampleHard.hard hn big hR (div_pos hγ hR) u norm
      (show 0<B by dsimp only [B];positivity) (show 3*B=η*p.R^2 by dsimp only [B];ring)
      ε eu deep dl budget T dur
    exact ⟨D',fail T le_rfl⟩
  apply SeparableLogisticThreeSampleCompact.hard I hn hR hγ ep eu hc (le_of_not_ge big) large η hp T
  exact cap.trans (Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg c)) (by norm_num)))

end LongTails.Proofs.SeparableLogisticThreeSampleBudget
