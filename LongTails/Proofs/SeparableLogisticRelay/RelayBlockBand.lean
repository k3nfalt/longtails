import LongTails.Proofs.SeparableLogisticRelay.RelayFreeCorridor
namespace LogisticUniformCollision.Warm
open Replay Param Set
lemma block_corridor {B:ℝ} {f:Frame} {seed w:State} (C:Corridor B f seed) (pitch:B*f.δ≤1/1000)
    (small:f.δ≤1/10^9) (s:f.s≤f.δ) (base:0≤w.h) (init:w.E≥ -25/1000)
    (energy:B*w.E≤ -(65/100)*Real.log B) (center:W w f∈Icc (1871/10000:ℝ) (1879/10000))
    (j:ℕ) (cap:j≤30):
    Corridor B f (orbit B f w j):=by
  let p:=orbit B f w j
  have b:0<B:=by linarith only [C.large]
  have jj:(j:ℝ)≤30:=by exact_mod_cast cap
  have hn:=height f B w j C.axial
  have en:=energy_drift B f w C.pitch C.delta.1 j
  change |p.E-w.E|≤_ at en
  have hd:|p.h-w.h|≤30*f.δ:=by rw [abs_of_nonneg (sub_nonneg.mpr hn.1)];nlinarith only [hn.2,mul_le_mul jj s C.axial (by norm_num : (0:ℝ)≤30)]
  have ed:|p.E-w.E|≤120*f.δ:=by nlinarith only [en,mul_le_mul_of_nonneg_right jj C.delta.1]
  have rr:|f.K+f.b/f.a|≤11:=by
    have a:0<f.a:=by linarith only [C.angle1.1]
    have r:f.b/f.a∈Icc (0:ℝ) 2:=⟨div_nonneg (by linarith only [C.angle2.1]) a.le,(div_le_iff₀ a).mpr (by linarith only [C.angle1.1,C.angle2.2])⟩
    rw [abs_le];constructor <;> linarith only [r.1,r.2,C.coeff.kk.1,C.coeff.kk.2]
  have Wd:|W p f-W w f|≤1350*f.δ:=by
    rw [show W p f-W w f=(p.h-w.h)-(f.K+f.b/f.a)*(p.E-w.E) by dsimp only [W];ring]
    apply (abs_sub _ _).trans;rw [abs_mul];nlinarith only [hd,mul_le_mul rr ed (abs_nonneg _) (by norm_num : (0:ℝ)≤11)]
  have therm:B*p.E≤ -(3/5)*Real.log B:=by nlinarith only [energy,mul_le_mul_of_nonneg_left (abs_le.mp ed).2 b.le,pitch,C.logarithm]
  exact {C with thermal:=therm
                height:=base.trans hn.1
                energy:=⟨by linarith only [init,(abs_le.mp ed).1,small],by by_contra! z;nlinarith only [mul_pos b z,therm,C.logarithm]⟩
                center:=⟨by linarith only [center.1,(abs_le.mp Wd).1,small],by linarith only [center.2,(abs_le.mp Wd).2,small]⟩}
end LogisticUniformCollision.Warm
