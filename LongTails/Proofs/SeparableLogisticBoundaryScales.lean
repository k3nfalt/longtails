import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticBoundaryScales

lemma denominator {d : ℝ} (hd : 0<d) (h : d≤1/10^6) :
    1≤Real.log (1/d) ∧ Real.log (1/d)≤2*Real.log (1/(200*d)) := by
  have hr : 10^6≤1/d := (le_div_iff₀ hd).mpr (by linarith only [h])
  have hlarge : Real.exp 1≤1/d := (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤10^6).trans hr
  have H := Real.log_le_log (by norm_num : (0:ℝ)<200^2) ((by norm_num : (200:ℝ)^2≤10^6).trans hr)
  rw [Real.log_pow] at H
  refine ⟨(Real.le_log_iff_exp_le (by positivity)).mpr hlarge,?_⟩
  rw [show 1/(200*d)=(1/d)/200 by ring,Real.log_div (show 1/d≠0 by positivity) (show (200:ℝ)≠0 by norm_num)]
  norm_num only [Nat.cast_ofNat] at H
  linarith only [H]

lemma upper {ε d : ℝ} (hε : 0<ε) (he : ε<Real.log 2) (hd : 0<d) (hc : d≤1/10^6) :
    let m := min (1/2:ℝ) (3*ε/2)
    Real.log (256/(m/2))/Real.log (1/(2*(100*d)))≤24*Real.log (2/ε)/Real.log (1/d) := by
  intro m
  obtain ⟨hD,hD'⟩ := denominator hd hc
  have hDp : 0<Real.log (1/d) := by linarith
  have hP : 0<Real.log (1/(200*d)) := by linarith
  have hep : ε≤1 := by linarith only [he,Real.log_two_lt_d9]
  have hm : ε/2≤m := le_min (by linarith) (by linarith)
  have hmp : 0<m := lt_of_lt_of_le (by positivity) hm
  have hbase : 2≤2/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2) hbase
  have hN : 256/(m/2)≤512*(2/ε) := by
    rw [div_le_iff₀ (by positivity),mul_comm (512:ℝ) _,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hε]
    linarith only [hm]
  have H := Real.log_le_log (by positivity) hN
  rw [show (512:ℝ)=2^9 by norm_num,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at H
  have hpos := Real.log_pos (show 1<2/ε by linarith)
  have hnum : Real.log (256/(m/2))≤12*Real.log (2/ε) := by linarith only [H,hL,hpos]
  rw [show 2*(100*d)=200*d by ring,div_le_div_iff₀ hP hDp]
  nlinarith only [mul_le_mul_of_nonneg_right hnum hDp.le,mul_le_mul_of_nonneg_left hD' hpos.le]

lemma lower {ε d c : ℝ} (hε : 0<ε) (hd : 0<d) (hl : d≤1/10^6) (hc : c=33/4+d)
    (j : ℕ) (hj : 0<j) (hj' : (j:ℝ)≤Real.log (2/ε)/(6400*Real.log (1/d))) :
    let a := 1-(1+(33/4)/c)/2
    let Q := (1/(6*ε))^(1/100:ℝ)
    let V := Q/(1024*max (c/2) (27/a))
    (j:ℝ)+1≤Real.log V/(4*Real.log (1/a)) := by
  intro a Q V
  have hcp : 0<c := by linarith only [hc,hd]
  have hcl : c≤9 := by linarith only [hc,hl]
  have heq : a=d/(2*c) := by dsimp only [a]; field_simp; linarith only [hc]
  have ha : 0<a := heq ▸ (by positivity)
  have ha' : a<1 := by rw [heq,div_lt_one (by positivity)]; linarith only [hc,hd]
  have hM : c/2≤27/a := (le_div_iff₀ ha).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ha'.le hcp.le,hcl])
  have hE : 1/a=2*c/d := by rw [heq]; field_simp
  have hV : 1024*(27/a)=(1024*27*(2*c))*(1/d) := by rw [div_eq_mul_inv,←one_div a,hE]; ring
  have hR : 10^6≤1/d := (le_div_iff₀ hd).mpr (by linarith only [hl])
  obtain ⟨hD,_⟩ := denominator hd hl
  have hp : 0<Real.log (1/d) := by linarith only [hD]
  have hA : 0<Real.log (1/a) := Real.log_pos ((one_lt_div ha).mpr ha')
  have hAl : Real.log (1/a)≤2*Real.log (1/d) := by
    rw [hE,show 2*c/d=(2*c)*(1/d) by ring,Real.log_mul (by positivity) (by positivity)]
    linarith only [Real.log_le_log (by positivity : 0<2*c) ((by linarith only [hcl] : 2*c≤10^6).trans hR)]
  have hcost : Real.log (1024*(27/a))≤2*Real.log (1/d) := by
    rw [hV,Real.log_mul (by positivity) (by positivity)]
    linarith only [Real.log_le_log (by positivity : 0<1024*27*(2*c)) ((by linarith only [hcl] : 1024*27*(2*c)≤10^6).trans hR)]
  have h12 : Real.log 12≤Real.log (1/d) := Real.log_le_log (by norm_num) ((by norm_num : (12:ℝ)≤10^6).trans hR)
  have hQ : Real.log Q=(Real.log (2/ε)-Real.log 12)/100 := by
    dsimp only [Q]; rw [Real.log_rpow (by positivity),show 1/(6*ε)=(2/ε)/12 by ring,
      Real.log_div (by positivity) (by norm_num)]; ring
  have hV' : Real.log V=Real.log Q-Real.log (1024*(27/a)) := by
    dsimp only [V]; rw [max_eq_right hM,Real.log_div (by dsimp [Q]; positivity) (by positivity)]
  have hJ := (le_div_iff₀ (by positivity)).mp hj'
  have hn : 1≤(j:ℝ) := by exact_mod_cast hj
  rw [le_div_iff₀ (by positivity),hV',hQ]
  nlinarith only [hJ,hcost,h12,mul_le_mul_of_nonneg_left hAl (by positivity : 0≤(j:ℝ)+1),
    mul_le_mul_of_nonneg_right hn hp.le,hp]

end LongTails.Proofs.SeparableLogisticBoundaryScales
