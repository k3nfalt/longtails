import LongTails.Proofs.SeparableLogisticHelperMultiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LongTails.Proofs.SeparableLogisticHotGeometry

lemma calibration {r k u c s g Z Δ : ℝ} (hr : 2≤r) (hk : 0<k) (hu : 3≤u)
    (hg : 0<g) (hcg : c*g^2=1) (hroom : r≤k^2*u*(u-2))
    (C : ℝ) (hC : C=(2*r^2+(u-2)*(k*u+r)^2)/(2*r)) (hc : C<c)
    (hs : s=(1+C/c)/2) (hZ : Z=g^2+r*(g^2+s/(u*k))^2/(s-r*g^2))
    (hΔ : Δ=r*s/(u*k)-k*(u-2)*Z) :
    0<s-r*g^2 ∧ s<1 ∧ 2*r*(1-s)/(k*u^2)≤Δ ∧ Z≤1 := by
  have hr' : 0<r := by linarith
  have hu' : 0<u := by linarith
  have hcp : 0<c := pos_of_mul_pos_left (hcg.trans_gt zero_lt_one) (sq_nonneg g)
  have hCr : r≤C := by
    rw [hC,le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (show 0≤u-2 by linarith) (sq_nonneg (k*u+r))]
  have hsg : C*g^2<s := by
    have hh : C/c=C*g^2 := by rw [div_eq_iff hcp.ne']; linear_combination -C*hcg
    rw [hs,hh]
    nlinarith only [mul_lt_mul_of_pos_right hc (sq_pos_of_pos hg),hcg]
  have hgap : 0<s-r*g^2 := by linarith only [hsg,mul_le_mul_of_nonneg_right hCr (sq_nonneg g)]
  have hs' : s<1 := by rw [hs]; linarith only [(div_lt_one hcp).mpr hc]
  have hpos : 0<s := by nlinarith only [hgap,mul_nonneg hr'.le (sq_nonneg g)]
  have hCeq := (eq_div_iff (show 2*r≠0 by positivity)).mp hC
  have hprod : Δ*(k*u^2*(s-r*g^2))=2*r*s*(s-C*g^2) := by
    rw [hΔ,hZ]
    field_simp [hk.ne',hu'.ne',hgap.ne']
    linear_combination s*g^2*hCeq
  have hp : 0<Δ := pos_of_mul_pos_left (hprod.trans_gt (by positivity [sub_pos.mpr hsg])) (by positivity)
  have hbound := hΔ ▸ hp
  have hku : 0<k*u := by positivity
  have hrhs : r*s/(u*k) ≤k*(u-2) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs'.le hr'.le,hroom]
  have hsC : s-C*g^2=1-s := by
    have h := (eq_div_iff hcp.ne').mpr (show C*g^2*c=C by linear_combination C*hcg)
    linarith only [hs,h]
  have hmin : 2*r*(1-s)/(k*u^2)≤Δ := by
    rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hgap).mp
    rw [mul_assoc Δ,hprod,hsC]
    nlinarith only [mul_nonneg (show 0≤2*r*(1-s) by positivity [sub_pos.mpr hs']) (show 0≤r*g^2 by positivity)]
  refine ⟨hgap,hs',hmin,?_⟩
  apply (mul_le_mul_iff_right₀ (show 0<k*(u-2) from mul_pos hk (by linarith))).mp
  linarith only [hp,hΔ,hrhs]

lemma rounds {r k : ℝ} (hr : 0<r) (hk : 0<k) (J : ℕ)
    (hJ : J=⌈Real.sqrt (1+r/k^2)/2⌉₊) :
    1≤J ∧ r≤k^2*(2*(J:ℝ)+1)*(2*(J:ℝ)-1) := by
  have hp : 0<1+r/k^2 := by positivity
  have he := hJ ▸ Nat.le_ceil (Real.sqrt (1+r/k^2)/2)
  have hj : 1≤J := by
    by_contra! h
    rw [show J=0 by omega,Nat.cast_zero] at he
    linarith only [he,Real.sqrt_pos.mpr hp]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (1+r/k^2)≤2*(J:ℝ) by linarith only [he]) 2
  rw [Real.sq_sqrt hp.le] at hsq
  have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg k)
  have hdiv : r/k^2*k^2=r := div_mul_cancel₀ _ (sq_pos_of_pos hk).ne'
  exact ⟨hj,by nlinarith only [h,hdiv]⟩

end LongTails.Proofs.SeparableLogisticHotGeometry
