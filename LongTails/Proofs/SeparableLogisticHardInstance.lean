import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticMultiplicities
import LongTails.Proofs.SeparableLogisticRareExecution

open LongTails.Setups.SeparableLogisticLossGD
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
  let e : Fin 3 ↪ Fin p.n := Fin.castLEEmb (by omega)
  let index : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let D : Data p := data index (first e p.R g) (second e p.R g) (rare e p.R g)
  have hmg : margin D = p.γ := by
    rw [show margin D = p.R*g from rare_margin index hk hrr e hR.le hg.le]
    dsimp [g]; field_simp
  have hrad : radius D = p.R := rare_radius index hk e hR hg.le hratio
  let m := (k : ℝ)/p.n
  let α := (r : ℝ)/p.n
  let c := m*slope g^2
  change 1/3 ≤ m at hm
  change m ≤ 1/2 at hm'
  change α ≤ 1/64 at hα'
  change 4*p.ε ≤ α*L at hforce
  change α ≤ 4*p.ε/L+2/(p.n : ℝ) at hround
  have hα : 0 < α := div_pos (by exact_mod_cast hrr) hr
  have hs := slope_sq hg.le hratio
  have hs' : (3:ℝ)/16 ≤ slope g^2 := by
    have hsq := pow_le_pow_left₀ hg.le hratio 2
    nlinarith
  have hc : 1/16 ≤ c := by
    dsimp [c]
    nlinarith [mul_le_mul hm hs' (by norm_num : (0:ℝ) ≤ 3/16) (by linarith : 0 ≤ m)]
  have hc' : c ≠ 0 := by linarith
  have hacc : p.ε < m*(Real.exp (-L)/2) := by
    rw [Real.exp_neg, Real.exp_log hi, one_div, inv_inv]
    nlinarith [mul_le_mul_of_nonneg_right hm hε.le]
  refine ⟨⟨D,hmg,hrad⟩, ?_⟩
  intro η hη t ht
  have hmiss (j : ℕ) (hj : j ≤ t) : p.ε < loss D ((step D η)^[j] 0) := by
    have hd := budget_mass (ε := p.ε) (L := L) (g := g) (α := α) p.n j hε (by linarith) hr hg
      hα.le hround ((Nat.cast_le.mpr hj).trans ht)
    change p.ε < loss (data index _ _ _) _
    rw [path_eq index e p.R g η j hc', loss_weights index e p.R g η _ hc']
    exact hard_horizon hg hc (by linarith) hm' hα hα' (mul_pos hη (sq_pos_of_pos hR))
      hL hacc hforce j hd
  change p.ε < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => hmiss j hj.le)]
  exact hmiss t le_rfl

end LongTails.Proofs.SeparableLogisticHardInstance
