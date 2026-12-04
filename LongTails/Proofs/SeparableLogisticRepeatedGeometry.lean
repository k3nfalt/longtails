import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticRepeatedGeometry

lemma smallest {r k c g : ℝ} (hr : 2≤r) (hk : 0<k) (hg : 0<g) (hcg : c*g^2=1)
    (b s : ℝ) (hb : b=k*(c-1)-2*r) (hb' : 2*r*Real.sqrt c ≤ b)
    (hs : s=2*r*k/(b+Real.sqrt (b^2-4*r^2*c))) :
    0<s-r*g^2 ∧ g^2*(r*k^2+s*k^2+2*r*k*s) = s*(k^2-r*s) := by
  have hc : 0<c := pos_of_mul_pos_left (hcg.trans_gt zero_lt_one) (sq_nonneg g)
  have hroot := Real.sq_sqrt hc.le
  have hpos : 0<b := (mul_pos (by linarith : 0<2*r) (Real.sqrt_pos.mpr hc)).trans_le hb'
  have hd : 0≤b^2-4*r^2*c := by
    have hh := pow_le_pow_left₀ (show 0≤2*r*Real.sqrt c by positivity) hb' 2
    nlinarith only [hh,congrArg (fun v : ℝ => 4*r^2*v) hroot]
  let d := Real.sqrt (b^2-4*r^2*c)
  have hd' : d^2=b^2-4*r^2*c := Real.sq_sqrt hd
  have hdp : 0≤d := Real.sqrt_nonneg _
  have hbpos : 0<b+d := by linarith
  have hds : s*(b+d)=2*r*k := (eq_div_iff hbpos.ne').mp hs
  have hsp : 0<s := by rw [hs]; exact div_pos (by positivity) hbpos
  have hle : d ≤ b := by nlinarith [show 0≤4*r^2*c by positivity]
  have hgap : r*g^2 < s := by
    apply (mul_lt_mul_iff_of_pos_right hbpos).mp
    rw [hds]
    have hlt : r*g^2*(b+d) ≤ r*g^2*(2*b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply hlt.trans_lt
    rw [hb]
    nlinarith only [congrArg (fun x:ℝ => 2*r*k*x) hcg,
      show 0<2*r*g^2*k+4*r^2*g^2 by positivity]
  refine ⟨sub_pos.mpr hgap,?_⟩
  have hq : c*r*s^2-b*k*s+r*k^2 = 0 := by
    have hh : s*(b-d)*(b+d)=2*r*k*(b-d) := by linear_combination (b-d)*hds
    have hprod : (b-d)*(b+d)=4*r^2*c := by nlinarith only [hd']
    rw [mul_assoc,hprod] at hh
    apply (mul_left_cancel₀ (show (4:ℝ)*r ≠ 0 by positivity))
    linear_combination s*hh - 2*r*k*hds
  apply (mul_left_cancel₀ hc.ne')
  linear_combination (r*k^2+s*k^2+2*r*k*s)*hcg + hq + (s*k)*hb

end LongTails.Proofs.SeparableLogisticRepeatedGeometry
