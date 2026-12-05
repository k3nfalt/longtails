import LongTails.Proofs.SeparableLogisticPaddedBounds
import LongTails.Proofs.SeparableLogisticPolynomialHorizon

namespace LongTails.Proofs.SeparableLogisticPaddedPolynomial

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPaddedBounds
open LongTails.Proofs.SeparableLogisticPairParameters

noncomputable def count (p : Params) : ℕ :=
  let g := p.γ/p.R
  let full := (p.n:ℕ)=10*⌊(p.n:ℝ)/10⌋₊
  let a := if full then g else g/Real.sqrt (1-g^2)
  let e := if full then p.ε else 2*p.ε
  if 10 ≤ (p.n:ℕ) ∧ g ≤ 1/2 ∧ a ≤ 1/2^128 ∧ e ≤ a^17/65536 then (turns a)^4 else 0

lemma hard {p : Params} (P : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (he : p.ε < Real.log 2) (η : ℝ) (hη : 0 < η) (t : ℕ) (ht : t ≤ count p) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases hz : t=0
  · exact ⟨P,by simpa only [hz,Function.iterate_zero_apply,loss_zero] using he⟩
  let g := p.γ/p.R
  have hgp : 0<g := div_pos hγ hR
  by_cases hfull : (p.n:ℕ)=10*⌊(p.n:ℝ)/10⌋₊
  · simp only [count,ite_eq_left hfull] at ht
    split at ht
    next h =>
      obtain ⟨D,hD⟩ := SeparableLogisticPolynomialHorizon.hard (p:=p) ⟨_,hfull⟩ hgp h.2.2.1 hR
        (by change p.R*(p.γ/p.R)=_; field_simp) hη he hε h.2.2.2
      exact ⟨D,hD t ht⟩
    next _ => omega
  simp only [count,ite_eq_right hfull] at ht
  split at ht
  next h =>
    obtain ⟨hn,hg,hsmall,hacc⟩ := h
    have hn' : 10<(p.n:ℕ) := by
      by_contra! h
      have hn'' : (p.n:ℕ)=10 := by omega
      exact hfull (by simp [hn''])
    let a := g/Real.sqrt (1-g^2)
    let q := active p 10
    have heq : q.γ/q.R=a := by dsimp only [q,active,a,g]; ring
    have hqp := (profile (p:=p) 10 hR hγ hg).1
    have hap : 0<a := heq ▸ div_pos hqp hR
    change a ≤ 1/2^128 at hsmall
    change 2*p.ε ≤ a^17/65536 at hacc
    have ha₁ : a ≤ 1 := hsmall.trans (by norm_num)
    have he' : 2*p.ε < Real.log 2 := by
      have hh := pow_le_one₀ hap.le ha₁ (n:=17)
      linarith only [hacc,hh,Real.log_two_gt_d9]
    apply realize 10 (by decide) hn' hR hγ hg hε η hη t
    intro _ α hα
    obtain ⟨D,hD⟩ := SeparableLogisticPolynomialHorizon.hard (p:=q) (by change 10 ∣ (10:ℕ); decide) hap hsmall hR
      (by rw [← heq]; change p.R*(q.γ/p.R)=q.γ; field_simp) hα he' (mul_pos (by norm_num) hε) hacc
    exact ⟨D,hD t ht⟩
  next _ => omega

end LongTails.Proofs.SeparableLogisticPaddedPolynomial
