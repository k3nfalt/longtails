import LongTails.Algorithms.SeparableLogisticDistributionRate
import LongTails.Proofs.SeparableLogisticAngles
import LongTails.Proofs.SeparableLogisticFineProfile

namespace LongTails.Proofs.SeparableLogisticSquareHorizon

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

set_option exponentiation.threshold 32768 in
lemma hard {p : Params} {η : ℝ} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (room : LongTails.Algorithms.SeparableLogisticDistributionRate.squareRange p)
    (hη : 0<η) (t : ℕ) (ht : t≤⌊(p.R/p.γ)^2*(1/Real.sqrt p.ε)/2^18000⌋₊) :
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  let H := 1/Real.sqrt p.ε
  let g := p.γ/p.R
  have hp : 0<H := by dsimp [H]; positivity
  have hg : 0<g := div_pos hγ hR
  have inv : (p.R/p.γ)^2=1/g^2 := by dsimp only [g];field_simp
  have rg : p.R*g=p.γ := by dsimp only [g];field_simp
  have hs : p.ε*H^2=1 := by dsimp only [H];rw [div_pow,one_pow,Real.sq_sqrt hε.le];field_simp
  have Ht : t≤⌊H/(2^18000*g^2)⌋₊ := by
    apply ht.trans (Nat.floor_mono _)
    rw [inv]; change 1/g^2*H/2^18000≤H/(2^18000*g^2)
    apply le_of_eq;ring
  obtain ⟨hn,hnH,hc⟩ := room
  rw [inv] at hc
  by_cases big : 2^16384≤H
  · have gg := SeparableLogisticAngles.pair_margin P 0 0
    have hr := (SeparableLogisticComparator.norm_signed_le P.val 0).trans_eq P.property.2
    have g₁ : g≤1 := (div_le_one hR).mpr (by linarith only [gg.trans (norm_add_le _ _),hr])
    obtain ⟨D,hD⟩ := SeparableLogisticFineProfile.dense P hg g₁ hR rg hη hε he hs hnH hn big hc
    exact ⟨D,hD _ Ht⟩
  exact SeparableLogisticFineProfile.small_at P hg hR rg hη hε he hs hnH hn (le_of_not_ge big) _ Ht

end LongTails.Proofs.SeparableLogisticSquareHorizon
