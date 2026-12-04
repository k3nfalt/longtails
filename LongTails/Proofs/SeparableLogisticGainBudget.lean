import LongTails.Proofs.SeparableLogisticAngularCount
import LongTails.Proofs.SeparableLogisticAngles
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticGainBudget

open LongTails.Algorithms.SeparableLogisticDistributionRate
open LongTails.Setups.SeparableLogisticLossGD

lemma compact {g H n : ℝ} (hg : 0<g) (hg' : g≤1) :
    let u := effective g
    let X := max 1 (H/(128*n*Real.log (16*H)))
    X^(max (Real.log (1+u/32)/Real.log 4) (min 1 (g*Real.sqrt (Real.log X))/2^30))≤2*gain g n H := by
  let u := effective g
  let x := H/(128*n*Real.log (16*H))
  let X := max 1 x
  let Y := max 1 (u*x)
  let a := Real.log (1+u/32)/Real.log 4
  let b := min 1 (g*Real.sqrt (Real.log X))/2^30
  have hu : 0<u := SeparableLogisticAngularCount.effective_pos hg
  have hu' : u≤1 := SeparableLogisticAngularCount.effective_le hg hg'
  have hX : 1≤X := le_max_left _ _
  have hY : 1≤Y := le_max_left _ _
  have h4 : 1≤Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  have h4' : 0<Real.log 4 := zero_lt_one.trans_le h4
  have ha : 0≤a := div_nonneg (Real.log_nonneg (by linarith only [hu] : 1≤1+u/32)) h4'.le
  have ha' : a≤u/32 := by
    apply (div_le_iff₀ h4').mpr
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0<1+u/32)
    nlinarith only [hh,mul_le_mul_of_nonneg_left h4 hu.le]
  have hXY : u*X≤Y := by
    by_cases hx : x≤1
    · dsimp only [X]; rw [max_eq_left hx,mul_one]; exact hu'.trans hY
    · dsimp only [X]; rw [max_eq_right (le_of_not_ge hx)]; exact le_max_right _ _
  have hY' : 0<Y := zero_lt_one.trans_le hY
  have hX' : 0<X := zero_lt_one.trans_le hX
  have hlog := Real.log_le_log (mul_pos hu hX') hXY
  rw [Real.log_mul hu.ne' hX'.ne'] at hlog
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hinv
  have hul := Real.log_nonpos hu.le hu'
  have hsmall : a*(-Real.log u) ≤ Real.log 2 := by
    have h₁ := mul_le_mul_of_nonneg_right ha' (neg_nonneg.mpr hul)
    have h₂ := mul_le_mul_of_nonneg_left hinv hu.le
    rw [mul_sub,mul_inv_cancel₀ hu.ne',mul_one] at h₂
    nlinarith only [h₁,h₂,Real.log_two_gt_d9,hu]
  have hx : X^a≤2*Y^a := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hX' _) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hY' _))).mp
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hY' _).ne',Real.log_rpow hX',Real.log_rpow hY']
    nlinarith only [mul_le_mul_of_nonneg_left hlog ha,hsmall]
  have hs : Y^a=scale u n H := by dsimp only [Y,a,x,scale]; rw [mul_div_assoc']
  change X^max a b≤2*gain g n H
  by_cases h : a≤b
  · rw [max_eq_right h]
    have h' : X^b≤gain g n H := le_max_right _ _
    linarith only [h',Real.rpow_pos_of_pos hX' b]
  · rw [max_eq_left (le_of_not_ge h)]
    rw [hs] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

lemma suffices_count {p : Params} (D : Instance p) (hγ : 0<p.γ) (hR : 0<p.R) :
    let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
    let g := p.γ/(2*p.R)
    let u := effective g
    let Z := H/(128*Real.log (16*H))
    let X := max 1 Z
    let Y := max 1 (Z/(p.n:ℝ))
    let V := max (Y^(Real.log (1+u/32)/Real.log 4)) (X^(min 1 (g*Real.sqrt (Real.log X))/2^30))
    count p≤⌈40000*(p.R/p.γ)^2*((p.n:ℝ)+H/V)⌉₊ := by
  let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
  let g := p.γ/(2*p.R)
  let u := effective g
  let Z := H/(128*Real.log (16*H))
  let X := max 1 Z
  let Y := max 1 (Z/(p.n:ℝ))
  let V := max (Y^(Real.log (1+u/32)/Real.log 4)) (X^(min 1 (g*Real.sqrt (Real.log X))/2^30))
  let G := combined g p.n H
  have hg : 0<g := by dsimp [g]; positivity
  have hs := SeparableLogisticAngles.pair_margin D 0 0
  have hnrm := (SeparableLogisticComparator.norm_signed_le D.val 0).trans_eq D.property.2
  have hγR : p.γ≤p.R := by linarith only [hs.trans (norm_add_le _ _),hnrm]
  have hg' : g≤1 := by dsimp only [g]; rw [div_le_one (by positivity)]; linarith
  have hc := compact (H:=H) (n:=(p.n:ℝ)) hg hg'
  have hn : 1≤(p.n:ℝ) := by exact_mod_cast p.n.pos
  have hH : 0<H := lt_of_lt_of_le (zero_lt_one.trans_le hn) (le_max_left _ _)
  have hY : Y=max 1 (H/(128*(p.n:ℝ)*Real.log (16*H))) := by dsimp only [Y,Z]; congr 1; ring
  rw [← hY] at hc
  have hgrid : X^(min 1 (g*Real.sqrt (Real.log X))/2^30)=gridScale g 1 H := by dsimp [X,Z,gridScale]; ring_nf
  have hG : 0<G := lt_of_lt_of_le (hgrid ▸ Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _) (le_max_right _ _)
  have hV : 0<V := lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _) (le_max_left _ _)
  have hc' : V≤2*G := by
    apply max_le
    · exact (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (le_max_left _ _)).trans
        (hc.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    · rw [hgrid]; exact (le_max_right _ _).trans (by change G≤2*G; linarith only [hG])
  have hdiv : H/G≤2*(H/V) := by rw [← mul_div_assoc,div_le_div_iff₀ hG hV]; nlinarith only [mul_le_mul_of_nonneg_left hc' hH.le]
  apply Nat.ceil_mono
  change 20000*(p.R/p.γ)^2*((p.n:ℝ)+H/G)≤40000*(p.R/p.γ)^2*((p.n:ℝ)+H/V)
  nlinarith only [mul_le_mul_of_nonneg_left hdiv (sq_nonneg (p.R/p.γ)),
    mul_nonneg (sq_nonneg (p.R/p.γ)) (zero_le_one.trans hn)]

end LongTails.Proofs.SeparableLogisticGainBudget
