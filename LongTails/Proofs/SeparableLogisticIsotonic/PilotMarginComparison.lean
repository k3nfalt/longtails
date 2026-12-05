import LongTails.Proofs.SeparableLogisticIsotonic.CutLebesgue
import LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior
import LongTails.Proofs.SeparableLogisticIsotonic.CutBarrier
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeDiscount

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
noncomputable section
open MeasureTheory Set CutDyadic LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep

lemma twin {n m ε P:ℝ} (nn:1≤n) (nm:n≤m) (ml:131072≤m) (root:m^3*ε=1)
    (ep:0<ε) (p1:1≤P):
    scale m P ε≤2*scale n P ε ∧ scale n P ε≤2*scale m P ε:=by
  have m1:=nn.trans nm
  obtain ⟨_,yes,_⟩:=Balance.crossing nn p1 ep
  obtain ⟨mh,other,_⟩:=Balance.crossing m1 p1 ep
  have hp:0<scale n P ε:=(zero_lt_one.trans_le nn).trans_le (Balance.crossing nn p1 ep).1
  have mp:0<m:=zero_lt_one.trans_le m1
  have paid:=CrossoverSize.low nn p1 ep
  have below:m≤scale n P ε:=by
    by_contra! bad
    have strict:=pow_lt_pow_left₀ bad hp.le (by decide:2≠0)
    have cmp:131072*(scale n P ε)^2<m^3:=by
      nlinarith only [mul_lt_mul_of_pos_left strict (by norm_num:(0:ℝ)<131072),mul_le_mul_of_nonneg_right ml (sq_nonneg m)]
    have no:=mul_lt_mul_of_pos_right cmp ep
    change 1≤131072*(scale n P ε)^2*ε at paid
    linarith only [no,paid,root]
  exact ⟨PrecisionInterior.trial m1 p1 ep below yes,PrecisionInterior.trial nn p1 ep (nm.trans mh) other⟩

lemma growth {n m ε C V D:ℝ} (nn:1≤n) (nm:n≤m) (ml:131072≤m)
    (root:m^3*ε=1) (ep:0<ε) (base:100000≤Real.log m)
    (lower:2147483648*Real.log m≤C) (cv:C≤V) (dn:0≤D) (cap:V+D≤2*C)
    (lg:Real.log (V+D)≤Real.log m/100) (K:ℕ) (kp:0<K)
    (v:ℝ→ℝ) (low:∀x∈Ioc C V,x≤v x) (up:∀x∈Ioc C V,v x≤x+D):
    (K:ℝ)*(volume.restrict (Ioc C V)).real {x | (2:ℝ)^(K+4)*scale n (x+D) ε≤scale n (v x) ε} ≤
      D*(2*Real.log (4*(V+D))+32*Real.log m*Real.sqrt (8*Real.log m/C)+1):=by
  let μ:=volume.restrict (Ioc C V)
  have m1:=nn.trans nm
  have cp:1≤C:=by linarith only [lower,base]
  have mp:0<m:=zero_lt_one.trans_le m1
  have acc:5*(-Real.log ε)≤19*Real.log m:=by
    have lr:=congrArg Real.log root
    rw [Real.log_mul (pow_ne_zero _ mp.ne') ep.ne',Real.log_pow,Real.log_one] at lr
    push_cast at lr
    linarith only [lr,base]
  have old:=CutLebesgue.exceptional m1 ep base lower cv dn cap lg acc (Nat.cast_pos.mpr kp)
  let bad: Set ℝ:={x | (2:ℝ)^(K+4)*scale n (x+D) ε≤scale n (v x) ε}
  have cmp:μ.real bad ≤ μ.real {x | (K:ℝ)+1≤(cutoff m x ε:ℝ)-(cutoff m (x+D) ε:ℝ)}:=by
    dsimp only [μ];rw [measureReal_restrict_apply' measurableSet_Ioc,measureReal_restrict_apply' measurableSet_Ioc]
    apply measureReal_mono
    · intro x hx
      obtain ⟨badx,rng⟩:=hx
      have x1:=cp.trans rng.1.le
      have vx1:=x1.trans (low x rng)
      have xd1:x≤x+D:=le_add_of_nonneg_right dn
      have band:v x≤2*x:=(up x rng).trans (by linarith only [rng.1.le,rng.2,cap])
      have close:=CutTypical.nearby m1 ep x1 (low x rng) band
      have pos:0<scale n (x+D) ε:=(zero_lt_one.trans_le nn).trans_le (Balance.crossing nn (x1.trans xd1) ep).1
      have a:scale n (v x) ε≤2*scale m (v x) ε:=(twin nn nm ml root ep vx1).2
      have b:scale m (x+D) ε≤2*scale n (x+D) ε:=(twin nn nm ml root ep (x1.trans xd1)).1
      have cc:scale m (v x) ε≤2*scale m x ε:=by
        change (2:ℝ)^(cutoff m (v x) ε)*m≤2*(2^(cutoff m x ε)*m)
        have one:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) close) mp.le
        simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using one
      refine ⟨?_,rng⟩
      by_contra! no
      change ¬ ((K:ℝ)+1≤(cutoff m x ε:ℝ)-(cutoff m (x+D) ε:ℝ)) at no
      have small:cutoff m x ε≤K+cutoff m (x+D) ε:=by
        have foo:(cutoff m x ε:ℝ)<K+1+(cutoff m (x+D) ε:ℝ):=by linarith only [no]
        have nat:cutoff m x ε<K+1+cutoff m (x+D) ε:=by exact_mod_cast foo
        omega
      have uph:scale m x ε≤2^K*scale m (x+D) ε:=by
        change (2:ℝ)^(cutoff m x ε)*m≤2^K*(2^(cutoff m (x+D) ε)*m)
        have u:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) small) mp.le
        simpa only [pow_add,mul_assoc] using u
      change (2:ℝ)^(K+4)*scale n (x+D) ε≤scale n (v x) ε at badx
      rw [pow_add] at badx
      nlinarith only [a,badx,cc,uph,mul_le_mul_of_nonneg_left b (show 0≤(2:ℝ)^K by positivity),mul_pos (show 0<(2:ℝ)^K by positivity) pos]
    · exact ne_top_of_le_ne_top (show volume (Ioc C V)≠⊤ by simp) (measure_mono inter_subset_right)
  exact (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _)).trans old

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge


namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep
open LogisticRenewal.Thermal

lemma priceGuard {t P:ℝ} (large:(2:ℝ)^100≤t) (cp:t^6≤P):
    let m:=t^4
    let Z:=3*m/4
    let u:=P-64*CalendarDepth.rampTariff Z P
    1≤u ∧ u≤PriceRatio.donor m P ∧ P≤2*u:=by
  intro m Z u
  have tl:1000000≤t:=by norm_num at large;linarith only [large]
  have t1:1≤t:=by linarith only [tl]
  have tp:=zero_lt_one.trans_le t1
  have mpos:0<m:=pow_pos tp 4
  have zpos:0<Z:=by dsimp only [Z];positivity
  have p1:1≤P:=(one_le_pow₀ t1).trans cp
  have pp:=zero_lt_one.trans_le p1
  have d1:=RadixReserve.positive Z P
  have e1:=RadixReserve.positive m P
  have wp:=zero_lt_one.trans_le d1
  have wq:=zero_lt_one.trans_le e1
  have comp:RadixReserve.width Z P≤RadixReserve.width m P:=by
    dsimp only [RadixReserve.width]
    gcongr
    dsimp only [Z];linarith only [mpos]
  have first:100*m/RadixReserve.width m P≤64*(128*Z/RadixReserve.width Z P):=by
    have left:100*m/RadixReserve.width m P≤100*m/RadixReserve.width Z P:=div_le_div_of_nonneg_left (by positivity) wp comp
    apply left.trans
    apply (div_le_iff₀ wp).mpr
    rw [mul_assoc,div_mul_cancel₀ _ wp.ne']
    dsimp only [Z];linarith only [mpos]
  have pitch:=CalendarPitch.cube pp
  have pos:0<CalendarPitch.pitch P:=Real.rpow_pos_of_pos pp _
  have leg:t^2≤CalendarPitch.pitch P:=by
    by_contra! no
    have strict:=pow_lt_pow_left₀ no pos.le (by decide:3≠0)
    nlinarith only [strict,cp,pitch]
  have second:100*m/RadixReserve.width m P≤64*(1024*(CalendarPitch.pitch P)^2):=by
    have small:=div_le_self (show 0≤100*m by positivity) e1
    have sq:=pow_le_pow_left₀ (sq_nonneg t) leg 2
    dsimp only [m] at *
    nlinarith only [small,sq,pow_pos tp 4]
  have avail:16384*m≤P:=by
    have sq:16384≤t^2:=by nlinarith only [tl,pow_le_pow_right₀ t1 (by decide:1≤2)]
    nlinarith only [mul_le_mul_of_nonneg_right sq (pow_nonneg tp.le 4),cp]
  have upper:64*CalendarDepth.rampTariff Z P≤8192*Z:=by
    have a:=min_le_left (128*Z/RadixReserve.width Z P) (1024*(CalendarPitch.pitch P)^2)
    have b:=div_le_self (show 0≤128*Z by positivity) d1
    change 64*(min _ _)≤_;linarith only [a,b]
  have mid:100*m/RadixReserve.width m P≤64*CalendarDepth.rampTariff Z P:=by
    unfold CalendarDepth.rampTariff
    rcases le_total (128*Z/RadixReserve.width Z P) (1024*(CalendarPitch.pitch P)^2) with h|h
    · simpa only [min_eq_left h] using first
    · simpa only [min_eq_right h] using second
  dsimp only [u,PriceRatio.donor]
  dsimp only [Z] at upper
  exact ⟨by linarith only [upper,avail,(one_le_pow₀ t1 (n:=4):1≤m)],by linarith only [mid],
    by linarith only [upper,avail,mpos]⟩

lemma originalLag {n m ε H t:ℝ} (size:(2:ℝ)^100≤t) (eq:t^4=Real.log m)
    (nn:1≤n) (nm:n≤m) (ml:131072≤m) (root:m^3*ε=1)
    (ep:0<ε) (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,t^6<v ∧ v≤2^86*t^6 ∧
        t/(2^117*(1+Real.log t))≤Real.log (scale n (v-64*CalendarDepth.rampTariff (3*t^4/4) v) ε)-
          Real.log (scale n v ε)+4*Real.log 2:=by
  obtain ⟨v,left,right,signal⟩:=CutBarrier.barrier size eq (nn.trans nm) ep mh cap acc
  obtain ⟨u1,uw,v2⟩:=priceGuard size left.le
  let u:=v-64*CalendarDepth.rampTariff (3*t^4/4) v
  let w:=PriceRatio.donor (t^4) v
  change 1≤u at u1;change u≤w at uw;change v≤2*u at v2
  have wp:0<RadixReserve.width (t^4) v:=zero_lt_one.trans_le (RadixReserve.positive _ _)
  have low:w≤v:=sub_le_self _ (div_nonneg (by positivity) wp.le)
  have v1:1≤v:=u1.trans (uw.trans low)
  have near:=CutTypical.nearby (nn.trans nm) ep u1 uw (low.trans v2)
  have ratio:scale m w ε≤2*scale m u ε:=by
    have r:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) near) (zero_le_one.trans (nn.trans nm))
    simpa only [scale,pow_add,pow_one,mul_comm,mul_left_comm,mul_assoc] using r
  have mpos:0<m:=zero_lt_one.trans_le (nn.trans nm)
  have npos:=zero_lt_one.trans_le nn
  have mhp:=mpos.trans_le (Balance.crossing (nn.trans nm) (u1.trans uw) ep).1
  have mv:=mpos.trans_le (Balance.crossing (nn.trans nm) v1 ep).1
  have nu:=npos.trans_le (Balance.crossing nn u1 ep).1
  have nv:=npos.trans_le (Balance.crossing nn v1 ep).1
  have rise:scale m w ε≤4*scale n u ε:=by linarith only [ratio,(twin nn nm ml root ep u1).1]
  have fall:= (twin nn nm ml root ep v1).2
  have a:=Real.log_le_log mhp rise
  have b:=Real.log_le_log nv fall
  rw [Real.log_mul (by norm_num:(4:ℝ)≠0) nu.ne',show (4:ℝ)=2^2 by norm_num,Real.log_pow] at a
  rw [Real.log_mul (by norm_num:(2:ℝ)≠0) mv.ne'] at b
  refine ⟨v,left,right,?_⟩
  change _≤Real.log (scale m w ε)-Real.log (scale m v ε)+Real.log 2 at signal
  change _≤Real.log (scale n u ε)-Real.log (scale n v ε)+4*Real.log 2
  push_cast at a
  linarith only [signal,a,b]

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
