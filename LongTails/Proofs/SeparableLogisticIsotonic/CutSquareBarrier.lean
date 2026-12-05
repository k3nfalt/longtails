import LongTails.Proofs.SeparableLogisticIsotonic.SquareMarginComparison
namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section
lemma squareBarrier {n ε H t:ℝ} (big:(2:ℝ)^100≤t) (eq:t^6=Real.log n)
    (nn:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1):
    ∃v,t^8<v ∧ v≤2^85*t^8 ∧ ∀d:ℝ,t^4≤d→d≤1024*t^6→
    t/2^117≤Real.log (scale n (v-d) ε)-Real.log (scale n v ε)+Real.log 2 ∧
    t/2^117≤3*(2048*t^6*d/v)*Real.log 2:=by
  have one:1≤t:=by linarith only [big]
  have pos:=zero_lt_one.trans_le one
  have powt (i j:ℕ)(h:i≤j):t^i≤t^j:=pow_le_pow_right₀ one h
  have rad:t^6*Real.sqrt (t^6/t^8)=t^5:=by
    rw [show t^6/t^8=(1/t)^2 by field_simp,Real.sqrt_sq (by positivity)]
    field_simp
  have inf:100000≤t^6:=by linarith only [big,powt 1 6 (by decide)]
  have fl:2048*t^6≤t^8:=by
    have h:2048≤t^2:=by linarith only [big,powt 1 2 (by decide)]
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg pos.le 6)]
  have logR:Real.log (8192*(2^85*t^8))≤t^5/2^32:=by
    rw [show (8192:ℝ)*(2^85*t^8)=2^98*t^8 by ring,Real.log_mul (by positivity) (pow_ne_zero _ pos.ne'),Real.log_pow,Real.log_pow]
    push_cast
    have dom:2^40*t≤t^5:=by
      have h:2^40≤t^4:=by linarith only [big,powt 1 4 (by decide)]
      nlinarith only [mul_le_mul_of_nonneg_right h pos.le]
    linarith only [dom,big,Real.log_le_sub_one_of_pos pos,Real.log_two_lt_d9]
  have sep:=CutObstruction.separation eq inf (show 32*t^6≤t^8 by linarith only [fl,pow_pos pos 6]) (E:=(2:ℝ)^85*t^8)
    (by nlinarith only [pow_pos pos 8]) nn ep nh cap acc (by rwa [rad])
  rw [rad] at sep
  obtain ⟨v,lo,hi,a,al,av,gap,drop⟩:=mesh (fun x=>Real.log (scale n x ε))
    (pow_pos pos 8) (pow_pos pos 4) (powt 4 8 (by decide)) (by positivity) sep
  have pay:t/2^117≤Real.log (scale n a ε)-Real.log (scale n v ε):=by
    convert drop using 1;field_simp [pos.ne']
  refine ⟨v,lo,hi,?_⟩
  intro d low high
  have one':1≤v-d:=by linarith only [fl,high,lo,one_le_pow₀ (n:=6) one]
  have ne:=CutTypical.nearby nn ep one' (show v-d≤a by linarith only [gap,low]) (show a≤2*(v-d) by linarith only [av,fl,lo,high])
  have rel:scale n a ε≤2*scale n (v-d) ε:=by
    have b:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ne) (zero_le_one.trans nn)
    simpa only [scale,pow_add,pow_one,mul_comm,mul_left_comm,mul_assoc] using b
  have hpos (x:ℝ):0<scale n x ε:=mul_pos (by positivity) (zero_lt_one.trans_le nn)
  have logh:=Real.log_le_log (hpos _) rel
  rw [Real.log_mul (by norm_num) (hpos _).ne'] at logh
  constructor
  · linarith only [pay,logh]
  · have vp:0<v:=(pow_pos pos 8).trans lo
    have t2:t^2/2^85≤2048*t^6*d/v:=by
      apply (le_div_iff₀ vp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hi (pow_nonneg pos.le 2),mul_le_mul_of_nonneg_left low (pow_nonneg pos.le 6),pow_nonneg pos.le 10]
    have non:0≤2048*t^6*d/v:=(by positivity : 0≤t^2/2^85).trans t2
    nlinarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le non,t2,powt 1 2 (by decide),pos]
end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep CalendarPitch
noncomputable section

lemma squarePrices {t v:ℝ} (big:(2:ℝ)^100≤t) (low:t^8≤v):
    let z:=t^6
    let q:=100*z/RadixReserve.width z v
    t^4≤min q (spare z v):=by
  intro z q
  have t1:1≤t:=by linarith only [big]
  have pos:=zero_lt_one.trans_le t1
  have von:1≤v:=(one_le_pow₀ t1).trans low
  have root: t^4≤Real.sqrt v:=by
    have h:=(Real.sqrt_le_sqrt low)
    rwa [show t^8=(t^4)^2 by ring,Real.sqrt_sq (pow_nonneg pos.le _)] at h
  have son:1≤Real.sqrt v:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt von
  have log:Real.log (z/Real.sqrt v)≤6*Real.log t:=by
    have h:=Real.log_le_log (div_pos (pow_pos pos 6) (zero_lt_one.trans_le son)) (div_le_self (pow_nonneg pos.le 6) son)
    simpa only [z,Real.log_pow,Nat.cast_ofNat] using h
  have bound:RadixReserve.width z v≤2*t:=by
    dsimp only [RadixReserve.width]
    linarith only [max_le (mul_nonneg (by norm_num : (0:ℝ)≤6) (Real.log_nonneg t1)) log,Real.log_le_sub_one_of_pos pos,t1]
  have ds:t^4≤q:=by
    dsimp only [q];apply (le_div_iff₀ (zero_lt_one.trans_le (RadixReserve.positive _ _))).mpr
    dsimp only [z];nlinarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg pos.le 4),
        pow_le_pow_right₀ t1 (by decide:5≤6),pow_nonneg pos.le 6]
  refine le_min ds ?_
  unfold spare
  have bsize:=mul_le_mul_of_nonneg_right (show (100:ℝ)≤1024 by norm_num) (show 0≤z/RadixReserve.width z v by positivity [RadixReserve.positive z v])
  have first:t^4≤1024*z/RadixReserve.width z v:=by dsimp only [q] at ds;linarith only [ds,bsize,mul_div_assoc 100 z (RadixReserve.width z v),mul_div_assoc 1024 z (RadixReserve.width z v)]
  have leg {b:ℝ} (ge:1/2≤b):Real.sqrt v≤v^b:=by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le von ge
  have a:=leg (b:=2/3) (by norm_num)
  have b:=leg (b:=6/11) (by norm_num)
  have pitchEq:(pitch v)^2=v^(2/3:ℝ):=by unfold pitch;rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans von)];norm_num
  rw [pitchEq]
  exact le_min first (le_min (by linarith only [root,a,Real.sqrt_nonneg v])
    (le_min (by linarith only [root,b,Real.sqrt_nonneg v]) (by linarith only [root,Real.sqrt_nonneg v])))
lemma preparedBarrier {n ε H t:ℝ} (big:(2:ℝ)^100≤t) (eq:t^6=Real.log n)
    (nn:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1):
    ∃v,t^8<v ∧ v≤2^85*t^8 ∧
    let z:=t^6
    let q:=100*z/RadixReserve.width z v
    let d0:=min (1024*z/RadixReserve.width z v) (4096*(pitch v)^2)
    (∀d:ℝ, d=q ∨ d=spare z v ∨ d=pilotSpare z v ∨ d=d0 →
      t/2^117≤Real.log (scale n (v-d) ε)-Real.log (scale n v ε)+Real.log 2) ∧
    t/2^117≤3*(passes z v:ℝ)*Real.log 2:=by
  obtain ⟨v,lo,hi,cost⟩:=squareBarrier big eq nn ep nh cap acc
  refine ⟨v,lo,hi,?_⟩
  intro z q d0
  have small:=squarePrices big lo.le
  change t^4≤min q (spare z v) at small
  have le0:spare z v≤pilotSpare z v:=by rw [spare_form];exact min_le_left ..
  have le1:pilotSpare z v≤d0:=by
    dsimp only [pilotSpare,d0];rw [←min_assoc];exact min_le_left ..
  have w0:=RadixReserve.positive z v
  have zpos:0≤z:=by dsimp [z];positivity
  have lim:d0≤1024*z:=(min_le_left ..).trans (div_le_self (by positivity) w0)
  have loS:=small.trans (min_le_right ..)
  have capS:=le0.trans (le1.trans lim)
  refine ⟨?_,?_⟩
  · intro d hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact (cost _ (small.trans (min_le_left ..)) ((div_le_self (by positivity) w0).trans (by linarith only [zpos]))).1
    · exact (cost _ loS capS).1
    · exact (cost _ (loS.trans le0) (le1.trans lim)).1
    · exact (cost _ (loS.trans (le0.trans le1)) lim).1
  · apply (cost _ loS capS).2.trans
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
