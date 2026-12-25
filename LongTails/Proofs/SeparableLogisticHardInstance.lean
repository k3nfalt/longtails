import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticMultiplicities
import LongTails.Proofs.SeparableLogisticRareExecution

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticRareExecution
open LongTails.Proofs.SeparableLogisticRareHorizon
open LongTails.Proofs.SeparableLogisticMultiplicities
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticHardInstance

lemma exists_hard (p : Params) (hn : 512 ≤ (p.n : ℕ)) (hε : 0 < p.ε) (he : p.ε ≤ 1/512)
    (hR : 0 < p.R) (hγ : 0 < p.γ) (hratio : p.γ/p.R ≤ 1/8) :
    ∃ D : Instance p, ∀ η : ℝ, 0 < η → ∀ t : ℕ,
      (t : ℝ) ≤ min (p.n : ℝ) (Real.log (1/(16*p.ε))/p.ε) / (17179869184*(p.γ/p.R)^2) →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  classical
  let g := p.γ/p.R
  let L := Real.log (1/(16*p.ε))
  have hg : 0 < g := div_pos hγ hR
  have hr : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hi : 0 < 1/(16*p.ε) := by positivity
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le hi).mpr
    refine le_trans (le_of_lt (Real.exp_one_lt_three : Real.exp 1 < (3 : ℝ))) ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨k,r,hk,hrr,hsum,hm,hm',hα',hforce,hround⟩ := choose_counts p.n hn hε hL he
  obtain ⟨hc,D,run⟩ := sample p hk hrr hsum hR hγ hratio hm
  let m := (k : ℝ)/p.n
  let α := (r : ℝ)/p.n
  let c := m*slope g^2
  change 1/3 ≤ m at hm
  change m ≤ 1/2 at hm'
  change α ≤ 1/64 at hα'
  change 4*p.ε ≤ α*L at hforce
  change α ≤ 4*p.ε/L+2/(p.n : ℝ) at hround
  have hα : 0 < α := div_pos (by exact_mod_cast hrr) hr
  change 1/16 ≤ c at hc
  have hacc : p.ε < m*(Real.exp (-L)/2) := by
    rw [Real.exp_neg, Real.exp_log hi, one_div, inv_inv]
    nlinarith [mul_le_mul_of_nonneg_right hm hε.le]
  refine ⟨D,fun η hη t ht => run η t ?_⟩
  intro j hj
  have hd := budget_mass (ε := p.ε) (L := L) (g := g) (α := α) p.n j hε (by linarith) hr hg
    hα.le hround ((Nat.cast_le.mpr hj).trans ht)
  exact hard_horizon hg hc (by linarith) hm' hα hα' (mul_pos hη (sq_pos_of_pos hR))
    hL hacc hforce j hd

end LongTails.Proofs.SeparableLogisticHardInstance
