import LongTails.Proofs.SeparableLogisticRelay.AdjustableCalibration
import LongTails.Proofs.SeparableLogisticRelay.AdjustableClock
import LongTails.Proofs.SeparableLogisticRelay.AdjustablePhysical
namespace LogisticUniformCollision.Adjustable
open Real Set
lemma chosen_height {B c A M s t h:ℝ} (big:1≤A) (cp:0<c) (bp:0<B) (ba:A≤B) (csize:100≤c)
    (mass:c/12≤M*A ∧ M*A≤c/9) (vertical:s∈Icc (1/c) (50/c))
    (part:t∈Icc (1/8:ℝ) (1/4)) (err:|h-s*(M+t)|≤15/(1000*B)) (large:10^8≤A):
    1/(20*A)≤h ∧ h≤22/100:=by
  have ap:0<A:=zero_lt_one.trans_le big
  have sp:0≤s:=(show 0≤1/c by positivity).trans vertical.1
  have mp:0≤M:=nonneg_of_mul_nonneg_left ((show 0≤c/12 by positivity).trans mass.1) ap
  have tpos:0≤t:=by linarith only [part.1]
  have m0:c/(12*A)≤M:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [mass.1])
  have m1:M≤c/(9*A):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [mass.2])
  have lo:1/(12*A)≤s*(M+t):=calc
    _= (1/c)*(c/(12*A)):=by field_simp
    _≤s*(M+t):=mul_le_mul vertical.1 (by linarith only [m0,tpos]) (by positivity) sp
  have diff:15/(1000*B)≤(15/1000)/A:=by rw [div_le_div_iff₀ (by positivity) ap];nlinarith only [ba]
  have err':=abs_le.mp (err.trans diff)
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    have hi:=(le_div_iff₀ ap).mp err'.2
    have low:=mul_le_mul_of_nonneg_right err'.1 ap.le
    have eq: -((15/1000)/A)*A= -(15/1000:ℝ):=by field_simp
    rw [eq] at low
    have c0:=(div_le_iff₀ (show 0<12*A by positivity)).mp lo
    nlinarith only [low,c0]
  · have hi: s*M≤(50:ℝ)/(9*A):=calc
          s*M≤(50/c)*(c/(9*A)):=mul_le_mul vertical.2 m1 mp (by positivity)
          _=_:=by field_simp
    have tiny:50/(9*A)≤1/100:=(div_le_iff₀ (by positivity)).mpr (by linarith only [large])
    have lowc:50/c≤1/2:=(div_le_iff₀ cp).mpr (by linarith only [csize])
    have et:(15/1000)/A≤1/1000:=(div_le_iff₀ ap).mpr (by linarith only [large])
    nlinarith only [err'.2,et,hi.trans tiny,mul_le_mul (vertical.2.trans lowc) part.2 tpos (by norm_num : (0:ℝ)≤1/2)]
lemma reltemp {B c A x:ℝ} (ap:10^8≤A) (room:10^6*A≤c) (bp:0≤B):
    let base:=B*(A/c);B*width c A x∈Icc (base/2) (2*base):=by
  intro q;obtain ⟨_,_,_,a,b⟩:=interval ap room x
  constructor
  · have h:=mul_le_mul_of_nonneg_left a bp
    calc q/2=B*(A/(2*c)):=by dsimp only [q];ring
         _≤_:=h
  · calc _≤B*(2*A/c):=mul_le_mul_of_nonneg_left b bp
         _=2*q:=by dsimp only [q];ring
end LogisticUniformCollision.Adjustable
