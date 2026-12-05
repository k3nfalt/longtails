import LongTails.Algorithms.SeparableLogisticDistributionRate
import LongTails.Proofs.SeparableLogisticPracticalScale

namespace LongTails.Proofs.SeparableLogisticFeasibleRegime

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticDistributionRate
open SeparableLogisticPracticalScale

lemma room {n H c g : ℝ} (hn : 0<n) (hH : n≤H) (_hc : 0<c) (hg : 0<g) (hgc : 4*g^2*c=1) :
    let X := max 1 (H/(128*Real.log (16*H)))
    let L := Real.log X
    let z := Real.log (H/n)
    2^30*z≤L → 2^62*c*z^2≤L^3 → H≤n*gridScale g 1 H := by
  intro X L z h₁ h₂
  have hx : 1≤X := le_max_left _ _
  have hl : 0≤L := Real.log_nonneg hx
  have hH' := hn.trans_le hH
  have hz : 0≤z := Real.log_nonneg ((one_le_div hn).mpr hH)
  have root := Real.sq_sqrt hl
  have hsq : (2^30*z)^2≤(g*Real.sqrt L*L)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg g),
      congrArg (fun w : ℝ => 2^60*z^2*w) hgc,congrArg (fun w : ℝ => g^2*L^2*w) root]
  have hs' := (sq_le_sq₀ (mul_nonneg (by norm_num) hz) (mul_nonneg (mul_nonneg hg.le (Real.sqrt_nonneg _)) hl)).mp hsq
  have hv : z≤(min 1 (g*Real.sqrt L)/2^30)*L := by
    rcases le_total 1 (g*Real.sqrt L) with h|h
    · rw [min_eq_left h]; linarith only [h₁]
    · rw [min_eq_right h]; linarith only [hs']
  have eq : gridScale g 1 H=X^(min 1 (g*Real.sqrt L)/2^30) := by dsimp [gridScale,X,L]; simp
  rw [eq,← div_le_iff₀' hn]
  apply (Real.log_le_log_iff (div_pos hH' hn) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)).mp
  rw [Real.log_rpow (zero_lt_one.trans_le hx)]
  exact hv

lemma sample_count {p : Params} (_hε : 0<p.ε) (g : ℝ) (hg : g=p.γ/(2*p.R))
    (hroom : let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
      H≤(p.n:ℝ)*gridScale g 1 H) : count p≤⌈40000*(p.R/p.γ)^2*(p.n:ℝ)⌉₊ := by
  let n := (p.n:ℝ)
  let H := max n (1/Real.sqrt p.ε)
  let G := combined g n H
  have hn : 0<n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hpos : 0<gridScale g 1 H := Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _
  have hG : 0<G := hpos.trans_le (le_max_right _ _)
  have hdiv : H/G≤n := (div_le_iff₀ hG).mpr (hroom.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn.le))
  unfold count
  rw [←hg]; apply Nat.ceil_mono
  change 20000*(p.R/p.γ)^2*(n+H/G)≤40000*(p.R/p.γ)^2*n
  nlinarith only [mul_le_mul_of_nonneg_left hdiv (sq_nonneg (p.R/p.γ))]

lemma lower_scale {n c ε : ℝ} (hn : 2≤n) (hc : 100/49≤c) (he : 0<ε) (hf : n^2*ε≤1) :
    c*n/128≤SeparableLogisticPracticalScale.scale n c ε := by
  have hnp : 0<n := by linarith
  have hns : 4≤n^2 := by nlinarith only [sq_nonneg (n-2),hn]
  have he' : ε≤1/4 := by nlinarith only [hf,mul_le_mul_of_nonneg_right hns he.le]
  have hs : n≤max 1 (angular c*Real.log (2/ε))/ε := by
    rw [le_div_iff₀ he]; apply le_trans _ (le_max_left _ _)
    have hpow : n≤n^2 := by nlinarith only [sq_nonneg (n-1),hn]
    exact (mul_le_mul_of_nonneg_right hpow he.le).trans hf
  rw [SeparableLogisticPracticalScale.scale,samples,min_eq_left hs,max_eq_right (by linarith only [hc] : 0≤c-2)]
  have hΔ : 2/5≤Real.log 2-ε := by linarith only [Real.log_two_gt_d9,he']
  have hab : c/50≤c-2 := by linarith only [hc]
  have hh := mul_le_mul hab hΔ (by norm_num : (0:ℝ)≤2/5) (by linarith only [hc] : 0≤c-2)
  nlinarith only [mul_le_mul_of_nonneg_right hh hnp.le,mul_nonneg (show 0≤c by linarith only [hc]) hnp.le]

lemma range_formula (p : Params) :
    let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
    let g := p.γ/(2*p.R)
    let X := max 1 (H/(128*Real.log (16*H)))
    sampleRange p ↔ H≤(p.n:ℝ)*X^(min 1 (g*Real.sqrt (Real.log X))/2^30) := by
  simp only [sampleRange,gridScale,mul_one]

lemma two_of_range {p : Params} (hε : 0<p.ε) (he : p.ε<Real.log 2) (h : sampleRange p) : 2≤(p.n:ℕ) := by
  by_contra! hn
  have eq : (p.n:ℕ)=1 := by have hp := p.n.pos; omega
  have eq' : (p.n:ℝ)=1 := by exact_mod_cast eq
  have rt := Real.sqrt_pos.mpr hε
  have he' : Real.sqrt p.ε<1 := by nlinarith only [Real.sq_sqrt hε.le,he,Real.log_two_lt_d9,rt,sq_nonneg (Real.sqrt p.ε-1)]
  let H := 1/Real.sqrt p.ε
  have hH : 1<H := (lt_div_iff₀ rt).mpr (by simpa using he')
  let X := max 1 (H/(128*Real.log (16*H)))
  have hlog : Real.log 2≤Real.log (16*H) := Real.log_le_log (by norm_num) (by linarith only [hH])
  have hX : X<H := by
    apply max_lt hH
    rw [div_lt_iff₀ (by nlinarith only [hlog,Real.log_two_gt_d9] : 0<128*Real.log (16*H))]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans hH) (by linarith only [hlog,Real.log_two_gt_d9])
  have hpow : X^(min 1 ((p.γ/(2*p.R))*Real.sqrt (Real.log X))/2^30)≤X := by
    apply (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) _).trans_eq (Real.rpow_one _)
    have hmin := min_le_left 1 ((p.γ/(2*p.R))*Real.sqrt (Real.log X))
    linarith only [hmin]
  have Hle := (range_formula p).mp h
  rw [eq',max_eq_right hH.le,one_mul] at Hle
  exact (Hle.trans hpow).not_gt hX

end LongTails.Proofs.SeparableLogisticFeasibleRegime
