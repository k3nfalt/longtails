import LongTails.Proofs.SeparableLogisticRelay.ShortWarmLow
import LongTails.Proofs.SeparableLogisticRelay.RelayCapture

namespace LogisticUniformCollision.ShortSeed

open Replay Warm Real Set

lemma tape {B:ℝ} {f:Frame} {w:State} (big:10^8≤B) (G:LowGeometry f)
    (h:Near B f w (1/B)) (raw:|w.X f B|≤8) (out:|(orbit B f w 3).X f B|≤8) :
    let t:=r B f w 0 1
    let q:=r B f w 1 2
    let M:=(orbit B f w 1).third f
    |2*f.a-1-t-f.d*q|≤23/B ∧ |M-(W w f-f.b+f.d*t)|≤18/B :=by
  intro t q M
  have bp:0<B:=by linarith only [big]
  have az:f.a∈Icc (99/100:ℝ) 1:=⟨by linarith only [G.axial.1],G.axial.2⟩
  have dz:f.d∈Icc (0:ℝ) 1:=⟨by linarith only [G.coupling.1],by linarith only [G.coupling.2]⟩
  have bz:f.b∈Icc (0:ℝ) 1:=⟨by linarith only [G.cross.1],by linarith only [G.cross.2]⟩
  obtain ⟨u,v,_,_⟩:=residuals bp az dz bz G.norm h G.pitch
  let X:=w.X f B;let Y:=(orbit B f w 3).X f B
  change |(Y-X)/B-(2*f.a-1-t-f.d*q)|≤_ at u
  change |M-(W w f-f.b+f.d*t-f.b/f.a*(X/B))|≤_ at v
  have dif:|Y-X|≤16:=(abs_sub _ _).trans (by linarith only [raw,out])
  have dd:|(Y-X)/B|≤16/B:=by rw [abs_div,abs_of_pos bp];gcongr
  have dx:|X/B|≤8/B:=by rw [abs_div,abs_of_pos bp];gcongr
  have ratio:|f.b/f.a|≤2:=by
    rw [abs_of_nonneg (div_nonneg bz.1 (by linarith only [az.1])),div_le_iff₀ (by linarith only [az.1])]
    linarith only [az.1,bz.2]
  have rr:|f.b/f.a*(X/B)|≤16/B:=by
    rw [abs_mul];apply (mul_le_mul ratio dx (abs_nonneg _) (by norm_num)).trans_eq;ring
  simp only [div_eq_mul_inv,one_mul] at u v dd rr ⊢
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [(abs_le.mp u).1,(abs_le.mp u).2,(abs_le.mp dd).1,(abs_le.mp dd).2,
      (abs_le.mp v).1,(abs_le.mp v).2,(abs_le.mp rr).1,(abs_le.mp rr).2]

noncomputable def pivot (high:Bool) (f:Frame) (W:ℝ):ℝ :=
  if high then (f.b-W)/f.d else 2*f.a-1-f.d

noncomputable def dose (high:Bool) (f:Frame) (W:ℝ):ℝ :=
  if high then (2*f.a-1-pivot true f W)/f.d else 1

lemma estimated {B:ℝ} {f:Frame} {w:State} (big:10^8≤B) (G:LowGeometry f)
    (h:Near B f w (1/B)) (noise:exp (-B/1000)≤1/B) (cold:W w f≤19/100)
    (raw:|w.X f B|≤8) (out:|(orbit B f w 3).X f B|≤8) (hi:Bool)
    (branch:r B f w 0 1∈Icc (if hi then 55/100 else 14/100:ℝ) (if hi then 86/100 else 37/100)) :
    |r B f w 0 1-pivot hi f (W w f)|≤40/B ∧ |r B f w 1 2-dose hi f (W w f)|≤100/B :=by
  let t:=r B f w 0 1;let q:=r B f w 1 2;let M:=(orbit B f w 1).third f
  have bp:0<B:=by linarith only [big]
  obtain ⟨u,v⟩:=tape big G h raw out
  change |2*f.a-1-t-f.d*q|≤23/B at u
  change |M-(W w f-f.b+f.d*t)|≤18/B at v
  have dp:0<f.d:=by linarith only [G.coupling.1]
  have q0:q∈Icc (0:ℝ) 1:=Reset.probabilities B f (orbit B f w 1) 2
  have sig:q=sigmoid (-(B*M)):=rfl
  have small:23/B≤1/10000:=by rw [div_le_iff₀ bp];linarith only [big]
  have small':18/B≤1/10000:=by rw [div_le_iff₀ bp];linarith only [big]
  cases hi with
  | false =>
    change t∈Icc (14/100:ℝ) (37/100) at branch
    have neg:M≤ -1/1000:=by
      have p:=mul_le_mul G.coupling.2 branch.2 (by linarith only [branch.1]) (by norm_num)
      linarith only [p,cold,(abs_le.mp v).2,small',G.cross.1]
    have qo:|q-1|≤1/B:=by rw [abs_of_nonpos (by linarith only [q0.2])];linarith only [hot bp.le neg,noise,sig]
    have dd:|f.d*(q-1)|≤1/B:=by
      rw [abs_mul,abs_of_pos dp];apply (mul_le_mul (show f.d≤1 by linarith only [G.coupling.2]) qo (abs_nonneg _) zero_le_one).trans_eq;ring
    change |t-(2*f.a-1-f.d)|≤40/B ∧ |q-1|≤100/B
    constructor
    · simp only [div_eq_mul_inv,one_mul] at u dd ⊢;rw [abs_le];constructor <;> linarith only [(abs_le.mp u).1,(abs_le.mp u).2,(abs_le.mp dd).1,(abs_le.mp dd).2,inv_pos.mpr bp]
    · exact qo.trans (by gcongr; norm_num)
  | true =>
    change t∈Icc (55/100:ℝ) (86/100) at branch
    have lo:=mul_le_mul_of_nonneg_right G.coupling.1 q0.1
    have up:=mul_le_mul_of_nonneg_right G.coupling.2 q0.1
    have logits:|-(B*M)|≤4:=by apply raw_small <;> rw [←sig] <;>
      linarith only [(abs_le.mp u).1,(abs_le.mp u).2,small,lo,up,G.axial.1,G.axial.2,branch.1,branch.2]
    rw [abs_neg,abs_mul,abs_of_pos bp] at logits
    have M0:|M|≤4/B:=(le_div_iff₀ bp).mpr (by nlinarith only [logits])
    have residual:|f.d*t-(f.b-W w f)|≤22/B:=by simp only [div_eq_mul_inv] at M0 v ⊢;rw [abs_le];constructor <;> linarith only [(abs_le.mp M0).1,(abs_le.mp M0).2,(abs_le.mp v).1,(abs_le.mp v).2]
    have separate {z target err:ℝ} (e:|f.d*z-target|≤err) : f.d*|z-target/f.d|≤err :=by
      rw [←abs_of_pos dp,←abs_mul,abs_of_pos dp, mul_sub, mul_comm f.d (target/f.d),div_mul_cancel₀ _ dp.ne'];exact e
    have gain {z err constant:ℝ} (e:f.d*|z|≤err/B) (s:0≤constant)
        (bound:err≤(74999/100000)*constant) : |z|≤constant/B :=by
      apply (le_div_iff₀ bp).mpr
      have a:=mul_le_mul_of_nonneg_right G.coupling.1 (abs_nonneg z)
      nlinarith only [mul_le_mul_of_nonneg_right a bp.le,(le_div_iff₀ bp).mp e,bound]
    have tip:|t-(f.b-W w f)/f.d|≤40/B:=gain (separate residual) (by norm_num) (by norm_num)
    let p:=(f.b-W w f)/f.d
    have dr:|f.d*q-(2*f.a-1-p)|≤63/B:=by change |t-p|≤40/B at tip;simp only [div_eq_mul_inv] at u tip ⊢;rw [abs_le];constructor <;> linarith only [(abs_le.mp u).1,(abs_le.mp u).2,(abs_le.mp tip).1,(abs_le.mp tip).2]
    exact ⟨tip,gain (separate dr) (by norm_num) (by norm_num)⟩

end LogisticUniformCollision.ShortSeed
