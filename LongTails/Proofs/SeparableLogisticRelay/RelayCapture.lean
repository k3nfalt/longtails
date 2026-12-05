import LongTails.Proofs.SeparableLogisticRelay.RelayWarmPhysical
namespace LogisticUniformCollision.Warm
open Replay Set
lemma raw_small {x:ℝ} (lower:1/8≤Real.sigmoid x) (upper:Real.sigmoid x≤7/8): |x|≤4:=by
  have small:Real.exp (-4:ℝ)<1/8:=by
    rw [Real.exp_neg,←one_div,div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<8)]
    have E:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 4;rw [←Real.exp_nat_mul] at E;norm_num at E ⊢;linarith only [E]
  have cold:Real.sigmoid (-4)<1/8:= (Damping.sigmoid_bounds (by norm_num : (-4:ℝ)≤0)).2.trans_lt small
  rw [abs_le];constructor
  · by_contra! bad;have u:=Real.sigmoid_monotone bad.le;linarith only [lower,cold,u]
  · by_contra! bad;have u:=Real.sigmoid_monotone (show -x≤ -4 by linarith only [bad])
    rw [Real.sigmoid_neg] at u;linarith only [upper,cold,u]
lemma actual_drift {B η:ℝ} {f:Frame} {w:State} (b:10^8≤B) (tiny:η≤1/1000000)
    (no:Real.exp (-B/1000)≤1/100000) (a:f.a∈Icc (99999/100000:ℝ) 1)
    (d:f.d∈Icc (74999/100000:ℝ) (75001/100000)) (bb:f.b∈Icc (74999/100000:ℝ) (75001/100000))
    (z:f.z∈Icc (0:ℝ) 1) (h:Near B f w η) (k:f.k=4) (raw:|w.X f B|≤8)
    (wp:W w f∈Icc (187/1000:ℝ) (188/1000)) (out:|(orbit B f w 3).X f B|≤8) (dp:0<f.δ):
    let t:=r B f w 0 1;let step:=((orbit B f w 3).E-w.E)/f.δ
    (t∈Icc (55/100:ℝ) (86/100) → step∈Icc (398/1000:ℝ) (435/1000)) ∧
    (t∈Icc (14/100:ℝ) (37/100) → step∈Icc (-(2752/1000):ℝ) (-(2748/1000))) :=by
  intro t step
  let v:=r B f w 1 2;let M:=(orbit B f w 1).third f
  have sig:v=Real.sigmoid (-(B*M)):=rfl
  let e:=e₂ (r B f w)-4*e₃ (r B f w)
  have bp:0<B:=by linarith only [b]
  obtain ⟨mid,Y,E,err⟩:=comparison b tiny a d bb z h k raw
  change |M-(W w f-f.b+f.d*t)|≤1/100000 at mid
  change |(orbit B f w 3).X f B/B-(2*f.a-1-t-f.d*v)|≤1/100000 at Y
  have strong:|(orbit B f w 3).X f B/B|≤1/10^6:=by rw [abs_div,abs_of_pos bp,div_le_iff₀ bp];nlinarith only [b,out]
  have output:|2*f.a-1-t-f.d*v|≤1/10000:=abs_le.mpr ⟨by linarith only [(abs_le.mp Y).2,(abs_le.mp strong).1],by linarith only [(abs_le.mp Y).1,(abs_le.mp strong).2]⟩
  have dose:step=1+t-4*v+e:=by dsimp only [step];rw [E];field_simp [dp.ne'];dsimp only [e,t,v];ring
  have qq:v∈Icc (0:ℝ) 1:=Reset.probabilities B f (orbit B f w 1) 2
  have tt:t∈Icc (0:ℝ) 1:=Reset.probabilities B f w 1
  constructor
  · intro hi
    have dl:=mul_le_mul_of_nonneg_right d.1 qq.1;have du:=mul_le_mul_of_nonneg_right d.2 qq.1
    have r:|-(B*M)|≤4:=by apply raw_small <;> rw [←sig] <;> linarith only [(abs_le.mp output).1,(abs_le.mp output).2,a.1,a.2,dl,du,hi.1,hi.2]
    rw [abs_neg,abs_mul,abs_of_pos bp] at r
    have ml:|M|≤1/100000:=by by_contra! bad;nlinarith only [mul_lt_mul_of_pos_left bad bp,r,b]
    have center:|W w f-f.b+f.d*t|≤1/10000:=abs_le.mpr ⟨by linarith only [(abs_le.mp mid).2,(abs_le.mp ml).1],by linarith only [(abs_le.mp mid).1,(abs_le.mp ml).2]⟩
    exact (LogisticUniformRelay.high_dose tt qq a bb d wp center output dose err).2.2
  · intro lo
    have du:=mul_le_mul_of_nonneg_right d.2 tt.1
    have neg:M≤ -1/1000:=by linarith only [(abs_le.mp mid).2,wp.2,bb.1,du,lo.2]
    have hu:=hot bp.le neg
    rw [←sig] at hu
    exact LogisticUniformRelay.low_dose ⟨by linarith only [hu,no],qq.2⟩ a d output dose err
end LogisticUniformCollision.Warm
