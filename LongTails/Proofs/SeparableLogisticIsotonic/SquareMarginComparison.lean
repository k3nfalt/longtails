import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeDiscount
import LongTails.Proofs.SeparableLogisticIsotonic.PilotMarginComparison

namespace LongTails.Proofs.SeparableLogisticIsotonic
noncomputable section
open CalendarPrice

lemma square_strip {z C:ℝ} (cp:0<C) (log:0≤Real.log z)
    (strip:z^2≤C*(Real.log z)^2):z≤Real.sqrt C*Real.log z:=by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) log)
  rw [mul_pow,Real.sq_sqrt cp.le]
  exact strip

lemma CalendarPitch.squareRounds {z C:ℝ} (z1:1≤z) (cp:0<C) (strip:z^2≤C*(Real.log z)^2):
    passes z C≤⌈(2:ℝ)^107*Real.log z⌉₊:=by
  have zp:=zero_le_one.trans z1
  have sz:=square_strip cp (Real.log_nonneg z1) strip
  have fee:spare z C≤(2:ℝ)^96*Real.sqrt C:=by rw [spare_form];exact min_le_right ..
  apply Nat.ceil_mono
  rw [div_le_iff₀ cp]
  have use:=mul_le_mul_of_nonneg_left fee (show 0≤2048*z by positivity)
  have sqrt:=mul_le_mul_of_nonneg_right sz (Real.sqrt_nonneg C)
  nlinarith only [use,sqrt,congrArg (fun v=>v*Real.log z) (Real.sq_sqrt cp.le)]

lemma CalendarDepth.squareRounds {n P ε z Z:ℝ} {d:ℕ} (Y:Window n P ε z Z d)
    (strip:z^2≤P*(Real.log z)^2):
    discountedRounds Z P d≤⌈(2:ℝ)^100*((2:ℝ)^d)^2*Real.log z⌉₊:=by
  obtain ⟨low,_,_,_,_,floor,_,_⟩:=basic Y
  have zp:1≤z:=by linarith only [Y.large]
  have Zp:1≤Z:=by linarith only [low]
  have Pp:0<P:=by linarith only [floor,low]
  let s:ℝ:=2^d
  have sp:0<s:=pow_pos (by norm_num) _
  have bound:=square_strip Pp (Real.log_nonneg zp) strip
  have fee:tariff Z P≤(2:ℝ)^94*Real.sqrt P:=by rw [tariff_form];exact min_le_right ..
  have J:((levels Z):ℝ)≤7*Z:=(index Zp).2
  have width:32*Z≤s*z:=Y.width
  have jz:32*(levels Z:ℝ)≤7*s*z:=by linarith only [J,width]
  have zz:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound sp.le) (Real.sqrt_nonneg P)
  have sz:=mul_le_mul_of_nonneg_right jz (Real.sqrt_nonneg P)
  have base:(levels Z:ℝ)*Real.sqrt P≤7*(s*(P*Real.log z))/32:=by
    nlinarith only [zz,sz,congrArg (fun v=>s*(v*Real.log z)) (Real.sq_sqrt Pp.le)]
  apply Nat.ceil_mono
  rw [div_le_iff₀ Pp]
  have use:=mul_le_mul_of_nonneg_left fee (show 0≤256*(levels Z:ℝ)*s by positivity)
  change 256*(levels Z:ℝ)*(s*tariff Z P)≤2^100*s^2*Real.log z*P
  nlinarith only [use,mul_le_mul_of_nonneg_left base sp.le,
    mul_nonneg (sq_nonneg s) (mul_nonneg Pp.le (Real.log_nonneg zp))]

end
end LongTails.Proofs.SeparableLogisticIsotonic

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section

lemma mesh (f:ℝ→ℝ) {C d L:ℝ} (cp:0<C) (dp:0<d) (dc:d≤C) (lp:0≤L)
    (span:L≤f C-f ((2:ℝ)^85*C)):
    ∃v,C<v ∧ v≤2^85*C ∧ ∃a,C≤a ∧ a≤v ∧ v-a≤d ∧
      L*d/(2^86*C)≤f a-f v:=by
  let W:=(2:ℝ)^85*C-C
  have wp:0<W:=by dsimp [W];linarith only [cp]
  let N:=⌈W/d⌉₊
  have np:0<N:=Nat.ceil_pos.mpr (div_pos wp dp)
  have Np:0<(N:ℝ):=by exact_mod_cast np
  let h:=W/(N:ℝ)
  have hp:0<h:=div_pos wp Np
  have mul:(N:ℝ)*h=W:=mul_div_cancel₀ W Np.ne'
  have step:h≤d:=by
    apply (div_le_iff₀ Np).mpr
    exact (div_le_iff₀ dp).mp (Nat.le_ceil _) |>.trans_eq (mul_comm ..)
  let w (j:ℕ):=C+(j:ℝ)*h
  have start:w 0=C:=by simp [w]
  have finish:w N=2^85*C:=by dsimp only [w];rw [mul];dsimp [W];ring
  obtain ⟨i,lo,fall⟩:=CutObstruction.grid (fun j=>f (w j)) np
  have big:L≤(N:ℝ)*(f (w i)-f (w (i+1))):=by
    rw [start,finish] at fall
    exact span.trans fall
  have fn:0≤f (w i)-f (w (i+1)):=nonneg_of_mul_nonneg_right (lp.trans big) Np
  have lo0:C≤w i:=by dsimp only [w];linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hp.le]
  have hsum:w (i+1)=w i+h:=by dsimp only [w];rw [Nat.cast_add_one];ring
  have up:w (i+1)≤2^85*C:=by
    rw [←finish];dsimp only [w];gcongr;omega
  refine ⟨w (i+1),by linarith only [hsum,hp,lo0],up,w i,lo0,by linarith only [hsum,hp],by linarith only [hsum,step],?_⟩
  have bound:(N:ℝ)*d≤2^86*C:=by
    have lt:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg wp.le dp.le)) dp
    rw [add_mul,div_mul_cancel₀ _ dp.ne',one_mul] at lt
    change (N:ℝ)*d<W+d at lt
    dsimp only [W] at lt;linarith only [lt,dc,cp]
  apply (div_le_iff₀ (show 0<2^86*C by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right big dp.le,mul_le_mul_of_nonneg_right bound fn]

lemma drop {m ε H u:ℝ} (big:(2:ℝ)^100≤u) (eq:u^44=Real.log m)
    (mn:1≤m) (ep:0<ε) (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,u^66<v ∧ v≤2^85*u^66 ∧ ∃a,u^66≤a ∧ a≤v ∧ v-a≤u^36 ∧
      u^3/2^117≤Real.log (scale m a ε)-Real.log (scale m v ε):=by
  have one:1≤u:=by linarith only [big]
  have pos:=zero_lt_one.trans_le one
  have powu (i j:ℕ)(h:i≤j):u^i≤u^j:=pow_le_pow_right₀ one h
  have rad:u^44*Real.sqrt (u^44/u^66)=u^33:=by
    rw [show u^44/u^66=(1/u^11)^2 by field_simp,Real.sqrt_sq (by positivity)]
    field_simp
  have mm:=powu 1 44 (by decide)
  have inf:100000≤u^44:=by linarith only [big,mm]
  have fl:32*u^44≤u^66:=by
    have h:32≤u^22:=by linarith only [big,powu 1 22 (by decide)]
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg pos.le 44)]
  have logR:Real.log (8192*(2^85*u^66))≤u^33/2^32:=by
    rw [show (8192:ℝ)*(2^85*u^66)=2^98*u^66 by ring,Real.log_mul (by positivity) (pow_ne_zero _ pos.ne'),Real.log_pow,Real.log_pow]
    push_cast
    have dom:2^40*u≤u^33:=by
      have h:2^40≤u^32:=by linarith only [big,powu 1 32 (by decide)]
      nlinarith only [mul_le_mul_of_nonneg_right h pos.le]
    linarith only [dom,big,Real.log_le_sub_one_of_pos pos,Real.log_two_lt_d9]
  have sep:=CutObstruction.separation eq inf fl (E:=(2:ℝ)^85*u^66)
    (by nlinarith only [pow_pos pos 66]) mn ep mh cap acc (by rwa [rad])
  rw [rad] at sep
  obtain ⟨v,low,high,a,al,av,dist,loss⟩:=mesh (fun x=>Real.log (scale m x ε))
    (pow_pos pos 66) (pow_pos pos 36) (powu 36 66 (by decide)) (by positivity) sep
  refine ⟨v,low,high,a,al,av,dist,?_⟩
  convert loss using 1
  field_simp [pos.ne']

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section

private lemma previousPrice (Z P:ℝ) : CalendarDepth.pilotTariff Z P = min (CalendarDepth.rampTariff Z P) (2^60*P^(6/11:ℝ)) := (min_assoc ..).symm

lemma priorRoom {u P:ℝ} (big:(2:ℝ)^100≤u) (low:u^66≤P):
    let d:=64*CalendarDepth.pilotTariff (3*u^44/4) P
    u^36≤d ∧ 1≤P-d ∧ P≤2*(P-d):=by
  intro d
  have one:1≤u:=by linarith only [big]
  have pos:=zero_lt_one.trans_le one
  have old:=priceGuard (t:=u^11) (big.trans (by simpa only [pow_one] using pow_le_pow_right₀ one (by decide:1≤11)))
    (P:=P) (by rwa [←pow_mul])
  simp only [←pow_mul] at old
  change 1≤P-64*CalendarDepth.rampTariff (3*u^44/4) P ∧
    P-64*CalendarDepth.rampTariff (3*u^44/4) P≤PriceRatio.donor (u^44) P ∧
    P≤2*(P-64*CalendarDepth.rampTariff (3*u^44/4) P) at old
  have p1:1≤P:=(one_le_pow₀ one).trans low
  have r:1≤Real.sqrt P:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt p1
  have zl:Real.log (u^44/Real.sqrt P)≤44*Real.log u:=by
    have fall:=div_le_self (pow_nonneg pos.le 44) r
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (div_pos (pow_pos pos 44) (zero_lt_one.trans_le r)) fall
  have w:RadixReserve.width (u^44) P≤1+11*u:=by
    unfold RadixReserve.width
    have larger:0≤44*Real.log u:=mul_nonneg (by norm_num) (Real.log_nonneg one)
    linarith only [max_le larger zl,Real.log_le_sub_one_of_pos pos]
  have high:u^36≤100*u^44/RadixReserve.width (u^44) P:=by
    apply (le_div_iff₀ (zero_lt_one.trans_le (RadixReserve.positive _ _))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left w (pow_nonneg pos.le 36),pow_le_pow_right₀ one (by decide : 37≤44),pow_le_pow_right₀ one (by decide : 36≤44),pow_pos pos 44]
  have ram:u^36≤64*CalendarDepth.rampTariff (3*u^44/4) P:=by
    have h:=old.2.1;unfold PriceRatio.donor at h;linarith only [high,h]
  have frac:u^36≤P^(6/11:ℝ):=by
    have b:=Real.rpow_le_rpow (pow_nonneg pos.le 66) low (by norm_num:(0:ℝ)≤6/11)
    rw [←Real.rpow_natCast u 66,←Real.rpow_mul pos.le] at b
    norm_num at b;exact b
  have two:u^36≤64*(2^60*P^(6/11:ℝ)):=by nlinarith only [frac,pow_pos pos 36]
  have d0:d≤64*CalendarDepth.rampTariff (3*u^44/4) P:=by dsimp only [d];rw [previousPrice];exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  refine ⟨?_,by linarith only [d0,old.1],by linarith only [d0,old.2.2]⟩
  dsimp only [d];rw [previousPrice,mul_min_of_nonneg _ _ (by norm_num:0≤(64:ℝ))]
  exact le_min ram two

lemma previousLoss {n m ε H u:ℝ} (big:(2:ℝ)^100≤u) (eq:u^44=Real.log m)
    (nn:1≤n) (nm:n≤m) (ml:131072≤m) (root:m^3*ε=1) (ep:0<ε)
    (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,u^66<v ∧ v≤2^85*u^66 ∧
      u^3/2^117≤Real.log (scale n (v-64*CalendarDepth.pilotTariff (3*u^44/4) v) ε)-Real.log (scale n v ε)+3*Real.log 2:=by
  obtain ⟨v,vl,vu,a,al,av,dist,lag⟩:=drop big eq (nn.trans nm) ep mh cap acc
  let A:=v-64*CalendarDepth.pilotTariff (3*u^44/4) v
  obtain ⟨bill,A1,v2⟩:=priorRoom big vl.le
  change 1≤A at A1
  have aa:A≤a:=by dsimp only [A];linarith only [bill,dist]
  have floor:A≤v:=aa.trans av
  have p1:1≤v:=A1.trans floor
  have near:=CutTypical.nearby (nn.trans nm) ep A1 aa (av.trans v2)
  have inter:scale m a ε≤2*scale m A ε:=by
    have q:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) near) (zero_le_one.trans (nn.trans nm))
    simpa only [scale,pow_add,pow_one,mul_comm,mul_left_comm,mul_assoc] using q
  have top:scale m a ε≤4*scale n A ε:=by linarith only [inter,(twin nn nm ml root ep A1).1]
  have endp:scale n v ε≤2*scale m v ε:=(twin nn nm ml root ep p1).2
  have pos (v:ℝ)(v1:1≤v)(k:ℝ)(k1:1≤k):0<scale k v ε:=(zero_lt_one.trans_le k1).trans_le (Balance.crossing k1 v1 ep).1
  have b:=Real.log_le_log (pos a (A1.trans aa) m (nn.trans nm)) top
  have c:=Real.log_le_log (pos v p1 n nn) endp
  rw [Real.log_mul (by norm_num) (pos A A1 n nn).ne',show (4:ℝ)=2^2 by norm_num,Real.log_pow] at b
  rw [Real.log_mul (by norm_num) (pos v p1 m (nn.trans nm)).ne'] at c
  exact ⟨v,vl,vu,by push_cast at b;linarith only [lag,b,c]⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section

lemma bothLags {n m ε H u:ℝ} (big:(2:ℝ)^100≤u) (eq:u^44=Real.log m)
    (nn:1≤n) (nm:n≤m) (ml:131072≤m) (root:m^3*ε=1) (ep:0<ε)
    (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,u^66<v ∧ v≤2^85*u^66 ∧
      let Z:=3*u^44/4
      u^3/2^117≤Real.log (min (scale n (v-64*CalendarDepth.pilotTariff Z v) ε)
        (scale n (v-64*CalendarDepth.rampTariff Z v) ε))-Real.log (scale n v ε)+4*Real.log 2:=by
  obtain ⟨v,vl,vu,cost⟩:=previousLoss big eq nn nm ml root ep mh cap acc
  let Z:=3*u^44/4
  let A:=v-64*CalendarDepth.pilotTariff Z v
  let B:=v-64*CalendarDepth.rampTariff Z v
  have t1:1≤u:=by linarith only [big]
  have guard:=priceGuard (t:=u^11) (big.trans (by simpa only [pow_one] using pow_le_pow_right₀ t1 (by decide:1≤11))) (P:=v) (by rw [←pow_mul];exact vl.le)
  simp only [←pow_mul] at guard
  change 1≤B ∧ _ ∧ v≤2*B at guard
  have ba:B≤A:=by dsimp only [A,B];rw [previousPrice];gcongr;exact min_le_left _ _
  obtain ⟨dist,_,_⟩:=priorRoom big vl.le
  have av:A≤v:=by dsimp only [A];linarith only [dist,pow_pos (zero_lt_one.trans_le t1) 36]
  have le:=CutTypical.nearby nn ep guard.1 ba (av.trans guard.2.2)
  have rel:scale n A ε≤2*scale n B ε:=by
    have q:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) le) (zero_le_one.trans nn)
    simpa only [scale,pow_add,pow_one,mul_comm,mul_left_comm,mul_assoc] using q
  have apos:0<scale n A ε:=mul_pos (by positivity) (zero_lt_one.trans_le nn)
  have bpos:0<scale n B ε:=mul_pos (by positivity) (zero_lt_one.trans_le nn)
  have delta:=Real.log_le_log apos rel
  rw [Real.log_mul (by norm_num) bpos.ne'] at delta
  refine ⟨v,vl,vu,?_⟩
  change _≤Real.log (min (scale n A ε) (scale n B ε))-_+_
  change _≤Real.log (scale n A ε)-Real.log (scale n v ε)+_ at cost
  by_cases win:scale n A ε≤scale n B ε
  · rw [min_eq_left win];linarith only [cost,Real.log_nonneg (by norm_num:1≤(2:ℝ))]
  · rw [min_eq_right (le_of_not_ge win)];linarith only [cost,delta]

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
