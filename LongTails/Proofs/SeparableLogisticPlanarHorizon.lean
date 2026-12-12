import LongTails.Proofs.SeparableLogisticPlanarInstance
import LongTails.Proofs.SeparableLogisticPlanarScales
import LongTails.Proofs.SeparableLogisticWeightedHorizon

namespace LongTails.Proofs.SeparableLogisticPlanarHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPlanarScales
open LongTails.Proofs.SeparableLogisticPlanarInstance

lemma at_budget {p : Params} (P : Instance p) (hn : (p.n:ℕ)=2)
    (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (L : ℝ) (hL : 4096 ≤ L)
    (hgL : L ≤ Real.log ((p.R/p.γ)^2)) (hεL : L ≤ Real.log (1/p.ε)) (T : ℕ)
    (hT : (T:ℝ) ≤ L/(65536*(p.γ/p.R)^2)) :
    ∃ I : Instance p,∀ j ≤ T,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let g := p.γ/p.R
  let G := g^2
  let B := η*p.R^2/2
  have hg : 0 < g := div_pos hγ hR
  have hG : 0 < G := sq_pos_of_pos hg
  have hB : 0 < B := by dsimp [B]; positivity
  have hγ' : p.R*g=p.γ := by dsimp [g]; field_simp
  have hrec : 1/G=(p.R/p.γ)^2 := by dsimp [G,g]; field_simp
  rw [← hrec,one_div,Real.log_inv] at hgL
  rw [one_div,Real.log_inv] at hεL
  have hG' : G ≤ Real.exp (-L) := by rw [← Real.log_le_iff_le_exp hG]; linarith
  have hε' : p.ε ≤ Real.exp (-L) := by rw [← Real.log_le_iff_le_exp hε]; linarith
  have hsc : Real.exp (-L) ≤ 1/512 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp L,hL]
  have hg' : g ≤ 1/8 := by
    change g^2 ≤ _ at hG'
    nlinarith only [hG',hsc,hg,sq_nonneg (g-1/8)]
  by_cases ht : T=0
  · subst T; refine ⟨P,fun j hj => ?_⟩
    have : j=0 := by omega
    simpa only [this,Function.iterate_zero_apply,loss_zero] using he
  by_cases hs : B*p.ε*L ≤ 1
  · obtain ⟨I,hI⟩ := SeparableLogisticShortStep.hard (k:=1) (by decide) hn.symm hg hg' hR hγ' hB
      hε he (by rw [hn]; push_cast; linarith only [hε',hsc]) T (by
        change (p.n:ℝ)*p.ε*T*(B*G) ≤ 1/4096
        rw [hn]; push_cast
        have hh := (le_div_iff₀ (show 0 < 65536*G by positivity)).mp hT
        nlinarith only [mul_le_mul_of_nonneg_left hh (mul_pos hB hε).le,hs])
    have hEq : B*(p.n:ℝ)/p.R^2=η := by dsimp [B]; rw [hn]; push_cast; field_simp
    exact ⟨I,by simpa only [hEq] using hI⟩
  · obtain ⟨r,hr,hf⟩ := phase hL hG hG' hε hε' hB (le_of_lt (lt_of_not_ge hs)) T hT
    have hgap : p.γ^2 < p.R^2 := by
      have hh : p.γ < p.R := (div_lt_one hR).mp (show g < 1 by linarith)
      exact pow_lt_pow_left₀ hh hγ.le (by decide)
    apply realize hn hR hγ (by linarith only [hr.1] : 0 < r) (by linarith only [hr.2] : r ≤ 1)
      hgap (B:=B) (G:=G) (v:=1-G) _ _ T hε hf
    · dsimp [B,G,g]; field_simp
    · dsimp [B,G,g]; field_simp

end LongTails.Proofs.SeparableLogisticPlanarHorizon
