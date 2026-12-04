import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticIsotonic.PilotStage
import LongTails.Proofs.SeparableLogisticIsotonic.CutWidth
import LongTails.Proofs.SeparableLogisticIsotonic.LogisticPilotSource

namespace LogisticRenewal.Octave
noncomputable section

def price (P:ℝ) (i:ℕ) := P/(2:ℝ)^(24*i)
def room (D:ℝ) (i:ℕ) := D/(2:ℝ)^i
def shift (P D:ℝ) := D/(32*P)
def cut (P:ℝ) := P/2^30

lemma next (P D:ℝ) (i:ℕ) : price P (i+1)=price P i/2^24 ∧ room D (i+1)=room D i/2:=by
  constructor
  · unfold price;rw [Nat.mul_succ,pow_add,div_div]
  · unfold room;rw [pow_succ,div_div]

lemma ratio {P D:ℝ} (cap:2^160*P≤D^2) (i:ℕ):
    2^160*price P i≤(room D i)^2:=by
  dsimp only [price,room]
  rw [div_pow,←pow_mul,←mul_div_assoc]
  exact div_le_div₀ (sq_nonneg D) cap (by positivity)
    (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (by omega: i*2≤24*i))

lemma surcharge {P D:ℝ} (pp:0<P) (dp:0<D) (paid:2^160*P≤D^2) :
    2^51*(Real.sqrt P + 1/((shift P D)^3*cut P))≤D/16:=by
  have r:2^80*Real.sqrt P≤D:=by
    apply le_of_sq_le_sq _ dp.le
    rw [mul_pow,Real.sq_sqrt pp.le];convert paid using 1;norm_num
  have p4:=pow_le_pow_left₀ (mul_nonneg (by norm_num:(0:ℝ)≤2^160) pp.le) paid 2
  have h:2^80*(1/((shift P D)^3*cut P))≤D:=by
    dsimp only [shift,cut]
    field_simp [pp.ne',dp.ne']
    nlinarith only [p4,mul_pos pp dp]
  linarith only [r,h,dp]

lemma inherited {P D q:ℝ} (pp:0<P) (dp:0<D) (small:q≤cut P)
    :
    q≤price P 1/64 ∧ q*(shift (price P 1) (D/2))≤D/4096:=by
  have id:price P 1=P/2^24:=by norm_num [price]
  have a:0<P/2^24:=by positivity
  rw [id]
  constructor
  · dsimp only [cut] at small;linarith only [small]
  · dsimp only [shift,cut] at small ⊢
    rw [←mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num:0<(32:ℝ)) a)]
    nlinarith only [mul_le_mul_of_nonneg_right small dp.le]

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
open PilotLedger PilotFrontier
noncomputable section

def settings {P D U R:ℝ} {J:ℕ} {sizes:Sizes}
    (pp:0<P) (dp:0<D) (paid:2^160*P≤D^2) (large:2^40≤D) (low:D≤cut P)
    (range:U≤((2:ℝ)^(J+1)-1)/4) (rails:2≤sizes.ratio ∧ 2≤sizes.jump ∧ P≤sizes.jump ∧
      2*sizes.ratio≤sizes.jump ∧ R*sizes.ratio≤sizes.jump)
    (base:0≤sizes.base ∧ sizes.base≤1/80) (steps:J+2≤sizes.steps) : PilotStage.Settings := by
  let a:=shift P D
  let F:=cut P
  have ap:0<a:=by dsimp only [a,shift];positivity
  have fp:0<F:=by dsimp only [F,cut];positivity
  have cover:F≤P:=div_le_self pp.le (by norm_num)
  let S:=Real.sqrt P+1/(a^3*F)
  have s0:0≤S:=by dsimp only [S];positivity
  let B:=2^43*S
  have bp:0≤B:=mul_nonneg (by positivity) s0
  let T:=PilotStage.pricing a F B ap fp bp
  have allowance:T.allowance P≤D/16:=by
    have i0:0≤1/(a^3*P):=by positivity
    have f0:=Real.sqrt_nonneg F
    have avail:=surcharge pp dp paid
    change 2^51*S≤D/16 at avail
    change 2^47*(2*Real.sqrt P-1/(a^3*P))-2^47*(2*Real.sqrt F-1/(a^3*F))+B≤D/16
    dsimp only [S,B] at *
    nlinarith only [avail,i0,f0,Real.sqrt_nonneg P,show 0≤1/(a^3*F) by positivity]
  have head:2^150≤a*D:=by
    change 2^150≤D/(32*P)*D
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) pp)]
    nlinarith only [paid,pp]
  have slope:256*(524288:ℝ)≤D^2*a^2:=by
    have sq:=pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^150) head 2
    rw [mul_pow] at sq
    nlinarith only [sq]
  refine ⟨P,D,D+D/16,a,F,B,U,R,J,sizes,ap,fp,bp,cover,low,large,by linarith only [head],
    by nlinarith only [pp,paid],slope,le_rfl,?_,?_,range,rails,base,steps⟩
  · change T.allowance P+D≤D+D/16
    linarith only [allowance]
  · change 2*T.allowance P≤F
    linarith only [allowance,low,dp]

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic.CutWidth

lemma stageDepth {s:ℝ} (big:(512:ℝ)≤s) :
    ∃ N:ℕ, s≤(2:ℝ)^N ∧ (2:ℝ)^N≤2*s ∧ (N:ℝ)≤2*Real.log s+1 := by
  exact ⟨_,dyadic_cover (by linarith only [big] : 1≤s)⟩

lemma stages {s:ℝ} {N:ℕ} (big:(512:ℝ)≤s) (upper:(2:ℝ)^N≤2*s) {i:ℕ} (atMost:i≤N):
    let P:=price (4*s^80) i
    let D:=room (2^82*s^40) i
    2^40≤D ∧ 2^160*P≤D^2 ∧ D≤cut P :=by
  intro P D
  let v:ℝ:=2^i
  have sp:0<s:=by linarith only [big]
  have vp:0<v:=pow_pos (by norm_num) _
  have v1:1≤v:=one_le_pow₀ (by norm_num)
  have cap:v≤2*s:=(pow_le_pow_right₀ (by norm_num) atMost).trans upper
  have one:1≤s:=by linarith only [big]
  have eqP:P=4*s^80/v^24:=by dsimp only [P,v,price];rw [←pow_mul,Nat.mul_comm]
  have eqD:D=2^82*s^40/v:=rfl
  have room0:2^40≤D:=by
    rw [eqD,le_div_iff₀ vp]
    nlinarith only [cap,pow_le_pow_right₀ one (by decide : 1≤40),sp]
  have curvature:2^160*P≤D^2:=by
    apply ratio (i:=i)
    rw [mul_pow,←pow_mul]
    norm_num
    nlinarith only [pow_nonneg sp.le 80]
  have high:v^23≤2^23*s^23:=by simpa only [mul_pow] using pow_le_pow_left₀ vp.le cap 23
  have margin:(2:ℝ)^134≤s^17:=by
    have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤512) big 17
    norm_num at h ⊢;linarith only [h]
  have lim: (2:ℝ)^112*s^40*v^23≤4*s^80:=by
    have a:=mul_le_mul_of_nonneg_left high (pow_nonneg sp.le 40)
    have b:=mul_le_mul_of_nonneg_right margin (pow_nonneg sp.le 63)
    nlinarith only [a,b,pow_nonneg sp.le 80,pow_nonneg sp.le 63]
  refine ⟨room0,curvature,?_⟩
  dsimp only [cut]
  rw [eqD,eqP,div_div,div_le_div_iff₀ vp (mul_pos (pow_pos vp 24) (by norm_num))]
  nlinarith only [mul_le_mul_of_nonneg_right lim vp.le]

lemma terminalRadix {s:ℝ} {N:ℕ} (big:(512:ℝ)≤s) (lower:s≤(2:ℝ)^N) (upper:(2:ℝ)^N≤2*s):
    let P:=price (4*s^80) N
    let D:=room (2^82*s^40) N
    let r:=2*s^19
    2≤r ∧ P≤r^3 ∧ 1024*r^2≤D :=by
  intro P D r
  let v:ℝ:=2^N
  have sp:0<s:=by linarith only [big]
  have vp:0<v:=pow_pos (by norm_num) _
  have one:1≤s:=by linarith only [big]
  have h0:1≤s^19:=one_le_pow₀ one
  have eqP:P=4*s^80/v^24:=by dsimp only [P,v,price];rw [←pow_mul,Nat.mul_comm]
  change s≤v at lower
  change v≤2*s at upper
  refine ⟨by dsimp only [r];linarith only [h0],?_,?_⟩
  · rw [eqP,div_le_iff₀ (pow_pos vp 24)]
    dsimp only [r]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le lower 24) (pow_nonneg sp.le 57),
      pow_le_pow_right₀ one (by decide : 80≤81),pow_nonneg sp.le 80]
  · change 1024*(2*s^19)^2≤2^82*s^40/v
    rw [le_div_iff₀ vp]
    nlinarith only [mul_le_mul_of_nonneg_right upper (pow_nonneg sp.le 38),
      pow_le_pow_right₀ one (by decide : 39≤40),pow_nonneg sp.le 40]

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
open PilotFrontier LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice
noncomputable section

def dimensions (P R:ℝ) (N J i:ℕ) : Sizes where
  steps := J+(N-i)+2
  ratio := 4*(P+4)
  jump := 256*(P+4)*(P+R+4)
  base := 1/(80*(40:ℝ)^(N-i))

lemma structural {P R:ℝ} (pp:0≤P) (rp:0≤R) (N J i:ℕ) :
    let b:=dimensions P R N J i
    (2≤b.ratio ∧ 2≤b.jump ∧ P≤b.jump ∧ 2*b.ratio≤b.jump ∧ R*b.ratio≤b.jump) ∧
      (0≤b.base ∧ b.base≤1/80) ∧ J+2≤b.steps :=by
  intro b
  have rr:=mul_nonneg pp rp
  have sq:=sq_nonneg P
  have den:1≤(40:ℝ)^(N-i):=one_le_pow₀ (by norm_num)
  refine ⟨?_,?_,by dsimp only [b,dimensions];omega⟩
  · dsimp only [b,dimensions]
    constructor <;> (repeat' constructor) <;> nlinarith only [pp,rp,rr,sq]
  · dsimp only [b,dimensions]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by nlinarith only [den])⟩

lemma rampBounds {s Z:ℝ} {N:ℕ} (z0:10000000000≤Z) (big:(512:ℝ)≤s)
    (cap:s^80≤Z^2) (upper:(2:ℝ)^N≤2*s) (count:(N:ℝ)≤2*Real.log s+1):
    let P:=4*s^80
    let R:=2*(s^80+16)
    let J:=levels Z+N+4
    let b:=dimensions P R N J 0
    b.jump≤2*Z^10 ∧ b.ratio≤Z^8 ∧ 1/2≤Z^16*b.base ∧ (levels Z+1)*b.steps≤⌈Z^6⌉₊ :=by
  intro P R J b
  have z1:1≤Z:=by linarith only [z0]
  have zp:=zero_lt_one.trans_le z1
  have s1:1≤s:=by linarith only [big]
  have sp:=zero_lt_one.trans_le s1
  have s0:=pow_nonneg sp.le 80
  have z2:1≤Z^2:=one_le_pow₀ z1
  have z3:Z≤Z^3:=by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤3)
  have big3:=mul_le_mul_of_nonneg_right z0 (sq_nonneg Z)
  have rent:=mul_le_mul (by nlinarith only [cap,z2] : P+4≤8*Z^2)
    (by change 4*s^80+2*(s^80+16)+4≤_;nlinarith only [cap,z2] : P+R+4≤42*Z^2)
    (by dsimp only [P,R];linarith only [s0]) (by positivity)
  have hi:=mul_le_mul_of_nonneg_right z0 (pow_nonneg zp.le 4)
  have sj:=pow_le_pow_right₀ s1 (by decide:2≤80)
  have sz:s≤Z:=le_of_sq_le_sq (sj.trans cap) zp.le
  have ncap:(N:ℝ)≤3*Z:=by linarith only [count,Real.log_le_sub_one_of_pos sp,sz,zp.le]
  have level:((levels Z):ℝ)≤7*Z:=(index z1).2
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [b,dimensions]
    nlinarith only [rent,hi,pow_le_pow_right₀ z1 (by decide:5≤10),pow_nonneg zp.le 4]
  · dsimp only [b,dimensions,P]
    nlinarith only [cap,z2,big3,pow_le_pow_right₀ z1 (by decide:3≤8)]
  · have p6: (40:ℝ)^N≤(2^N:ℝ)^6 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have sup:=pow_le_pow_left₀ (show 0≤(2:ℝ)^N by positivity) upper 6
    have upper6:=pow_le_pow_right₀ s1 (by decide:6≤80)
    change 1/2≤Z^16*(1/(80*(40:ℝ)^(N-0)))
    rw [Nat.sub_zero,mul_one_div,le_div_iff₀ (by positivity)]
    nlinarith only [p6,sup,upper6,cap,big3,pow_le_pow_right₀ z1 (by decide:3≤16),sq_nonneg Z]
  · apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil (Z^6))
    change (((levels Z+1)*(J+(N-0)+2):ℕ):ℝ)≤Z^6
    dsimp only [J];push_cast
    simp only [Nat.sub_zero]
    have prod:=mul_le_mul (by linarith only [level,z1]:(levels Z:ℝ)+1≤8*Z)
      (by linarith only [level,ncap,z1]:(levels Z:ℝ)+N+4+N+2≤19*Z)
      (by positivity) (by positivity)
    nlinarith only [prod,big3,pow_le_pow_right₀ z1 (by decide:3≤6),sq_nonneg Z]

lemma amplitude {U:ℝ} {J N i:ℕ} (ord:i≤N) (top:U≤(2:ℝ)^J) :
    (2:ℝ)^i*U ≤ ((2:ℝ)^((J+N+4)+1)-1)/4 :=by
  have u:=mul_le_mul_of_nonneg_left top (show 0≤(2:ℝ)^i by positivity)
  have a:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) ord)
    (show 0≤(2:ℝ)^J by positivity)
  rw [show J+N+4+1=J+N+5 by omega,pow_add,pow_add]
  nlinarith only [u,a,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=N) (by norm_num:(1:ℝ)≤2))
    (one_le_pow₀ (n:=J) (by norm_num:(1:ℝ)≤2))]

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
open PilotFrontier PilotLedger Motif
noncomputable section

structure Design where
  s:ℝ
  N:ℕ
  U:ℝ
  R:ℝ
  J:ℕ
  big:(512:ℝ)≤s
  lower:s≤(2:ℝ)^N
  upper:(2:ℝ)^N≤2*s
  range:U≤(2:ℝ)^J
  rate:0≤R

namespace Design
variable (b:Design)
def P:=4*b.s^80
def D:=2^82*b.s^40
def Jmax:=b.J+b.N+4
def Pj (i:ℕ):=price b.P i
def Dj (i:ℕ):=room b.D i
def sizes (i:ℕ):=dimensions b.P b.R b.N b.Jmax i
lemma positive:0<b.P:=by dsimp only [P];positivity [show 0<b.s by linarith only [b.big]]
lemma under (i:ℕ):b.Pj i≤b.P:=div_le_self b.positive.le (one_le_pow₀ (by norm_num))
lemma room_pos (i:ℕ):0<b.Dj i:=by dsimp only [Dj,room,D];positivity [show 0<b.s by linarith only [b.big]]
lemma price_pos (i:ℕ):0<b.Pj i:=div_pos b.positive (by positivity)

def stage (i:ℕ) (hi:i≤b.N): PilotStage.Settings := by
  have facts:=stages b.big b.upper hi
  have bounds:=structural b.positive.le b.rate b.N b.Jmax i
  have rail:=bounds.1
  apply settings (P:=b.Pj i) (D:=b.Dj i) (R:=b.R) (sizes:=b.sizes i)
    (b.price_pos i) (b.room_pos i) facts.2.1 facts.1 facts.2.2 (amplitude hi b.range)
  · exact ⟨rail.1,rail.2.1,(b.under i).trans rail.2.2.1,rail.2.2.2⟩
  · exact bounds.2.1
  · exact bounds.2.2

lemma nextSizes {i:ℕ} (hi:i<b.N) :
    (b.sizes (i+1)).steps+1=(b.sizes i).steps ∧ (b.sizes i).base=(b.sizes (i+1)).base/40 :=by
  have diff:b.N-i=(b.N-(i+1))+1:=by omega
  dsimp only [sizes,dimensions]
  rw [diff,pow_succ];constructor
  · omega
  · ring

lemma transitions (i:ℕ) {C:ℝ} (cc:C≤b.P) :
    let a:=b.sizes i
    let v:=b.sizes (i+1)
    2*(C+2)≤a.ratio ∧ 20*(C+2)*v.ratio≤a.jump ∧ 40*b.R*v.ratio≤a.jump ∧ v.jump≤a.jump :=by
  dsimp only [sizes,dimensions]
  have n:=b.positive.le
  have sq:=sq_nonneg b.P
  have r:=b.rate
  have prod:=mul_nonneg n r
  have cmp:=mul_le_mul_of_nonneg_right cc (show 0≤b.P+4 by linarith only [n])
  constructor <;> (repeat' constructor) <;> nlinarith only [r,n,cc,sq,prod,cmp]

end Design
end
end LogisticRenewal.Octave
