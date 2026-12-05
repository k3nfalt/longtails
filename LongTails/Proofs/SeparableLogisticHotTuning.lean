import LongTails.Proofs.SeparableLogisticHotGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticHotTuning

lemma tune {n r k g c u s a L U D : ℝ}
    (hr : 2≤r) (hk : 1≤k) (hn : r+k=n) (hu : 3≤u)
    (hg : 0<g) (hcg : c*g^2=1) (hs : 1/2≤s) (hs' : s<1)
    (hgap : 0<s-r*g^2) (ha : a=(1-s)/(r-1))
    (hreserve : 2*r*(1-s)/(k*u^2)≤r*s/(u*k)-k*(u-2)*L)
    (hU : U=max (c/r) (n*u^2/(1-s)))
    (hD : D=min (r*g^2) ((1-s)/u)/8) :
    r≤U ∧ 1/a≤U ∧ 1≤32*D*U ∧ 0<D ∧ 2*D≤s ∧ D≤1/4 ∧
    2*D≤n*g^2/2 ∧ 4*D≤s ∧ 8*u≤s*(1024*U) ∧
    2*r*D/(u*k)+8/(1024*U)≤r*s/(u*k)-k*(u-2)*L ∧ n*u≤1024*U := by
  have hr' : 0<r := by linarith
  have hk' : 0<k := by linarith
  have hu' : 0<u := by linarith
  have hn' : 1≤n := by linarith
  have hθ := sub_pos.mpr hs'
  have hθ₁ : 1-s≤1 := by linarith
  have hu₁ : u≤u^2 := by nlinarith only [sq_nonneg (u-1),hu]
  have hNu : n*u≤n*u^2 := mul_le_mul_of_nonneg_left hu₁ (by linarith)
  have hNU := (div_le_iff₀ hθ).mp (hU ▸ le_max_right _ _)
  have hC := (div_le_iff₀ hr').mp (hU ▸ le_max_left _ _)
  have hnp : 0<n*u^2 := by positivity [lt_of_lt_of_le zero_lt_one hn']
  have hUp := pos_of_mul_pos_left (hnp.trans_le hNU) hθ.le
  have hNU' : n*u^2≤U := hNU.trans (by nlinarith only [mul_le_mul_of_nonneg_left hθ₁ hUp.le])
  have hUu : u≤U := (by nlinarith only [mul_le_mul_of_nonneg_right hn' hu'.le] : u≤n*u).trans (hNu.trans hNU')
  have hUr : r≤U := by nlinarith only [hNU',hn,hk,mul_le_mul_of_nonneg_left (show 1≤u^2 by linarith) (show 0≤n by linarith)]
  have hUa : 1/a≤U := by
    rw [ha,one_div_div]
    rw [div_le_iff₀ hθ]
    nlinarith only [hNU,hn,hk,mul_le_mul_of_nonneg_left (show 1≤u^2 by linarith) (show 0≤n by linarith)]
  have he₁ : 1≤(r*g^2)*U := by nlinarith only [hcg,mul_le_mul_of_nonneg_right hC (sq_nonneg g)]
  have he₂ : 1≤((1-s)/u)*U := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hu']
    nlinarith only [hNU,hNu,mul_le_mul_of_nonneg_right hn' hu'.le]
  have hDU : 1≤32*D*U := by
    rw [hD]
    rcases le_total (r*g^2) ((1-s)/u) with h|h
    · rw [min_eq_left h]; nlinarith only [he₁]
    · rw [min_eq_right h]; nlinarith only [he₂]
  have hDp : 0<D := by rw [hD]; exact div_pos (lt_min (by positivity) (div_pos hθ hu')) (by norm_num)
  have hDr : 8*D≤r*g^2 := by rw [hD]; linarith only [min_le_left (r*g^2) ((1-s)/u)]
  have hDu : 8*D*u≤1-s := by
    apply (le_div_iff₀ hu').mp
    rw [hD]; linarith only [min_le_right (r*g^2) ((1-s)/u)]
  have huLim : 8*u≤s*(1024*U) := by nlinarith only [mul_le_mul_of_nonneg_right hs hUp.le,hUu,hUp]
  have hpre₁ : 2*r*D/(u*k) ≤ r*(1-s)/(k*u^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hDu (show 0≤k*u*r by positivity),
      show 0≤D*k*u^2*r by positivity]
  have hpre₂ : 8/(1024*U) ≤ r*(1-s)/(k*u^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hnp,mul_le_mul_of_nonneg_right hNU hr'.le,
      mul_le_mul_of_nonneg_right (show k≤n by linarith) (sq_nonneg u),
      mul_le_mul_of_nonneg_right hr (show 0≤n*u^2 by positivity [le_of_lt hnp])]
  refine ⟨hUr,hUa,hDU,hDp,by linarith,by linarith,?_,by linarith,huLim,?_,by linarith only [hNu,hNU',hUp]⟩
  · nlinarith only [hDr,mul_le_mul_of_nonneg_right (show r≤n by linarith) (sq_nonneg g),hDp]
  · have hh := add_le_add hpre₁ hpre₂
    linarith only [hh,hreserve,show 2*r*(1-s)/(k*u^2)=2*(r*(1-s)/(k*u^2)) by ring]

lemma logarithmic {m d V a : ℝ} (hm : 0≤m) (hd : 0<d) (hV : 0<V) (ha : 0<a) (ha' : a≤1/2)
    (hb : m+1≤Real.log V/(4*d*Real.log (1/a))) :
    m+1≤min (V^(1/d)/2) (Real.log V/(2*d*Real.log (1/a))) := by
  have h₁ : (2:ℝ)≤1/a := (le_div_iff₀ ha).mpr (by linarith)
  have hlog : 1/2≤Real.log (1/a) := by linarith only [Real.log_le_log (by norm_num) h₁,Real.log_two_gt_d9]
  have hlog' : 0<Real.log (1/a) := by linarith
  have hm' := (le_div_iff₀ (by positivity)).mp hb
  have hpow := Real.rpow_pos_of_pos hV (1/d)
  have hln := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hV] at hln
  have he : 1/d*Real.log V*d=Real.log V := by field_simp
  have hb' : 2*(m+1)*d≤Real.log V := by
    nlinarith only [hm',mul_le_mul_of_nonneg_left hlog (show 0≤4*d*(m+1) by positivity)]
  refine le_min ?_ ?_
  · apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [hb',mul_le_mul_of_nonneg_right hln hd.le,he,hd]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [hm',mul_nonneg (show 0≤(m+1)*d by positivity) hlog'.le]

end LongTails.Proofs.SeparableLogisticHotTuning
