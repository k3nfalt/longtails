import LongTails.Proofs.SeparableLogisticPlanarInstance
import LongTails.Proofs.SeparableLogisticPlanarScales
import LongTails.Proofs.SeparableLogisticWeightedHorizon

namespace LongTails.Proofs.SeparableLogisticPlanarHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPlanarScales
open LongTails.Proofs.SeparableLogisticPlanarInstance

lemma room {L G : ℝ} (hL : 4096 ≤ L) (hG : 0 < G) (he : G ≤ Real.exp (-L))
    (T : ℕ) (hT : (T:ℝ) ≤ L/(65536*G)) : 16*(6+Real.log ((T:ℝ)+1))*G ≤ 1 := by
  have hgL : Real.log G ≤ -L := (Real.log_le_log hG he).trans_eq (Real.log_exp _)
  have hgL' : L ≤ Real.log (1/G) := by rw [one_div,Real.log_inv]; linarith
  have hLG : L ≤ 1/G-1 := hgL'.trans (Real.log_le_sub_one_of_pos (one_div_pos.mpr hG))
  obtain ⟨hu,hdu,hpow⟩ := scale hL
  let u := Real.exp (-(L/8))
  change u ≤ 1/8192 at hu
  rw [hpow,hdu,← pow_mul] at he
  change G ≤ u^8 at he
  have hlim : G ≤ (1/1024)^2 := he.trans ((pow_le_pow_left₀ (Real.exp_pos _).le hu 8).trans (by norm_num))
  have hg' : G ≤ 1/2 := by linarith
  have hGs := Real.sq_sqrt hG.le
  have hs : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  have hss : Real.sqrt G ≤ 1/1024 := by nlinarith only [hGs,hlim,hs,pow_two_nonneg (Real.sqrt G-1/1024)]
  have hG₂ : 0 < G^2 := sq_pos_of_pos hG
  have hlarge : (T:ℝ)+1 ≤ (1/G)^2 := by
    rw [div_pow,one_pow,le_div_iff₀ hG₂]
    have ht := (le_div_iff₀ (by positivity)).mp hT
    have hLg := (mul_le_mul_of_nonneg_right hLG hG.le)
    rw [sub_mul,one_div,inv_mul_cancel₀ hG.ne',one_mul] at hLg
    nlinarith only [mul_le_mul_of_nonneg_right ht hG.le,hLg,pow_le_pow_left₀ hG.le hg' 2,hG]
  have hlog := Real.log_le_log (by positivity : 0 < (T:ℝ)+1) hlarge
  rw [Real.log_pow] at hlog
  have heq : 1/G=(1/Real.sqrt G)^2 := by rw [div_pow,one_pow,hGs]
  have hlog' : Real.log (1/G)*G ≤ 2*Real.sqrt G := by
    rw [heq,Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
    have hb := mul_le_mul_of_nonneg_right hh hG.le
    have hr : 1/Real.sqrt G*G=Real.sqrt G := by
      field_simp; nlinarith only [hGs]
    rw [sub_mul,hr,one_mul] at hb
    push_cast; linarith only [hb,hG]
  push_cast at hlog
  nlinarith only [mul_le_mul_of_nonneg_right hlog hG.le,hlog',hss,hlim]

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
      hε he (by rw [hn]; push_cast; linarith only [hε',hsc]) T (by omega)
      (by simpa only [Nat.cast_one] using room hL hG hG' T hT) (by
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
