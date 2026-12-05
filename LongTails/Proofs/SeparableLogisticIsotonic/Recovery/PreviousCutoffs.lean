import LongTails.Proofs.SeparableLogisticIsotonic.CutSquareBarrier
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarDeep

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section
lemma drop149 {m ε H u:ℝ} (big:(2:ℝ)^100≤u) (eq:u^200=Real.log m)
    (mn:1≤m) (ep:0<ε) (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,u^298<v ∧ v≤2^85*u^298 ∧ ∃a,u^298≤a ∧ a≤v ∧ v-a≤u^149 ∧
      u^2/2^117≤Real.log (scale m a ε)-Real.log (scale m v ε):=by
  have one:1≤u:=by linarith only [big]
  have pos:=zero_lt_one.trans_le one
  have powu (i j:ℕ)(h:i≤j):u^i≤u^j:=pow_le_pow_right₀ one h
  have rad:u^200*Real.sqrt (u^200/u^298)=u^151:=by
    rw [show u^200/u^298=(1/u^49)^2 by field_simp,Real.sqrt_sq (by positivity)]
    field_simp
  have mm:=powu 1 200 (by decide)
  have inf:100000≤u^200:=by linarith only [big,mm]
  have fl:32*u^200≤u^298:=by
    have h:32≤u^98:=by linarith only [big,powu 1 98 (by decide)]
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg pos.le 200)]
  have logR:Real.log (8192*(2^85*u^298))≤u^151/2^32:=by
    rw [show (8192:ℝ)*(2^85*u^298)=2^98*u^298 by ring,Real.log_mul (by positivity) (pow_ne_zero _ pos.ne'),Real.log_pow,Real.log_pow]
    push_cast
    have dom:2^50*u≤u^151:=by
      have h:2^50≤u^150:=by linarith only [big,powu 1 150 (by decide)]
      nlinarith only [mul_le_mul_of_nonneg_right h pos.le]
    linarith only [dom,big,Real.log_le_sub_one_of_pos pos,Real.log_two_lt_d9]
  have sep:=CutObstruction.separation eq inf fl (E:=(2:ℝ)^85*u^298)
    (by nlinarith only [pow_pos pos 298]) mn ep mh cap acc (by rwa [rad])
  rw [rad] at sep
  obtain ⟨v,low,high,a,al,av,dist,loss⟩:=mesh (fun x=>Real.log (scale m x ε))
    (pow_pos pos 298) (pow_pos pos 149) (powu 149 298 (by decide)) (by positivity) sep
  refine ⟨v,low,high,a,al,av,dist,?_⟩
  convert loss using 1
  field_simp [pos.ne']

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section
lemma oldRates {t v:ℝ} (big:(2:ℝ)^100≤t) (lo:t^298≤v):
    let Z:=3*t^200/4
    t^149≤CalendarDepth.tariff Z v ∧
    CalendarDepth.tariff Z v≤CalendarDepth.pilotTariff Z v ∧
    CalendarDepth.pilotTariff Z v≤CalendarDepth.rampTariff Z v ∧
    CalendarDepth.rampTariff Z v≤128*Z:=by
  intro Z
  have t1:1≤t:=by linarith only [big]
  have pos:=zero_lt_one.trans_le t1
  have von:1≤v:=(one_le_pow₀ t1).trans lo
  have root:t^149≤Real.sqrt v:=by
    have h:=Real.sqrt_le_sqrt lo
    rwa [show t^298=(t^149)^2 by ring,Real.sqrt_sq (pow_nonneg pos.le _)] at h
  have son:1≤Real.sqrt v:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt von
  have zp:0<Z:=by dsimp [Z];positivity
  have lh:=Real.log_le_log (div_pos zp (zero_lt_one.trans_le son))
    ((div_le_self zp.le son).trans (show Z≤t^200 by dsimp [Z];nlinarith only [pow_nonneg pos.le 200]))
  rw [Real.log_pow] at lh
  have w:RadixReserve.width Z v≤51*t:=by
    dsimp only [RadixReserve.width]
    have lm:max 0 (Real.log (Z/Real.sqrt v))≤200*Real.log t:=
      max_le (mul_nonneg (by norm_num) (Real.log_nonneg t1)) (by exact_mod_cast lh)
    linarith only [lm, Real.log_le_sub_one_of_pos pos,t1]
  have a:t^149≤128*Z/RadixReserve.width Z v:=by
    apply (le_div_iff₀ (zero_lt_one.trans_le (RadixReserve.positive _ _))).mpr
    dsimp only [Z];nlinarith only [mul_le_mul_of_nonneg_left w (pow_nonneg pos.le 149),
      pow_le_pow_right₀ t1 (by decide:150≤200),pow_nonneg pos.le 200]
  have leg {b:ℝ} (ge:1/2≤b):Real.sqrt v≤v^b:=by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le von ge
  refine ⟨?_,?_,?_,?_⟩
  · unfold CalendarDepth.tariff
    rw [CalendarPitch.power (zero_le_one.trans von)]
    exact le_min a (le_min (by linarith only [root,leg (b:=2/3) (by norm_num),Real.sqrt_nonneg v])
      (le_min (by linarith only [root,leg (b:=6/11) (by norm_num),Real.sqrt_nonneg v])
        (by linarith only [root,Real.sqrt_nonneg v])))
  · rw [CalendarDepth.tariff_form];exact min_le_left ..
  · dsimp only [CalendarDepth.pilotTariff,CalendarDepth.rampTariff]
    rw [←min_assoc];exact min_le_left ..
  · exact (min_le_left ..).trans (div_le_self (by positivity) (RadixReserve.positive ..))
lemma actualOldDrop {n m ε H t:ℝ} (big:(2:ℝ)^100≤t) (eq:t^200=Real.log m)
    (nn:1≤n) (nm:n≤m) (ml:131072≤m) (root:m^3*ε=1)
    (ep:0<ε) (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,t^298<v ∧ v≤2^85*t^298 ∧
    ∀d:ℝ,t^149≤d→d≤8192*t^200→
    t^2/2^117≤Real.log (scale n (v-d) ε)-Real.log (scale n v ε)+3*Real.log 2:=by
  have one:1≤t:=by linarith only [big]
  have pos:=zero_lt_one.trans_le one
  obtain ⟨v,lo,hi,a,al,av,gap,drop⟩:=drop149 big eq (nn.trans nm) ep mh cap acc
  refine ⟨v,lo,hi,?_⟩
  have fl:32768*t^200≤t^298:=by
    have q:32768≤t^98:=by linarith only [big,pow_le_pow_right₀ one (by decide:1≤98)]
    nlinarith only [mul_le_mul_of_nonneg_right q (pow_nonneg pos.le 200)]
  intro d small large
  have eligible:1≤v-d:=by linarith only [fl,large,lo,one_le_pow₀ (n:=200) one]
  have higher:1≤v:=(one_le_pow₀ one).trans lo.le
  have ne:=CutTypical.nearby (nn.trans nm) ep eligible (show v-d≤a by linarith only [gap,small])
    (show a≤2*(v-d) by linarith only [av,fl,lo,large,pow_nonneg pos.le 200])
  have rel:scale m a ε≤2*scale m (v-d) ε:=by
    have b:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ne) (zero_le_one.trans (nn.trans nm))
    simpa only [scale,pow_add,pow_one,mul_comm,mul_left_comm,mul_assoc] using b
  have p (k x:ℝ)(hk:0<k):0<scale k x ε:=mul_pos (pow_pos (by norm_num) _) hk
  have np:=zero_lt_one.trans_le nn
  have mp:=np.trans_le nm
  have t1:=Real.log_le_log (p _ _ mp) rel
  have t2:=Real.log_le_log (p _ _ mp) (twin nn nm ml root ep eligible).1
  have t3:=Real.log_le_log (p _ _ np) (twin nn nm ml root ep higher).2
  rw [Real.log_mul (by norm_num) (p _ _ mp).ne'] at t1 t3
  rw [Real.log_mul (by norm_num) (p _ _ np).ne'] at t2
  linarith
end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LongTails.Algorithms.SeparableLogisticContactStep CalendarDepth CalendarPrice
noncomputable section
lemma oldRounds {t v:ℝ} (big:(2:ℝ)^100≤t) (lo:t^298≤v) (hi:v≤2^85*t^298):
    let Z:=3*t^200/4
    let l:=min (roundsUsed Z v 6) (discountedRounds Z v 6)
    t^2/2^117≤3*(l:ℝ)*Real.log 2:=by
  intro Z l
  have one:1≤t:=by linarith only [big]
  have tp:=zero_lt_one.trans_le one
  have powt (i j:ℕ)(h:i≤j):t^i≤t^j:=pow_le_pow_right₀ one h
  have v1:1≤v:=(one_le_pow₀ one).trans lo
  have vp:=zero_lt_one.trans_le v1
  have z1:1≤Z:=by dsimp only [Z];linarith only [big,powt 1 200 (by decide)]
  have tariff:t^149≤tariff Z v:=(oldRates big lo).1
  have sz:=index z1
  have deep:t^149≤(levels Z:ℝ):=by dsimp only [Z] at sz;linarith only [sz.1,powt 149 200 (by decide),pow_nonneg tp.le 200]
  have root:0≤Real.sqrt v:=Real.sqrt_nonneg _
  have basic:t^2/2^85≤256*(levels Z:ℝ)*(2:ℝ)^6*t^149/v:=by
    apply (le_div_iff₀ vp).mpr
    have up:=mul_le_mul_of_nonneg_left hi (pow_nonneg tp.le 2)
    have down:=mul_le_mul_of_nonneg_right sz.1 (pow_nonneg tp.le 149)
    dsimp only [Z] at down
    nlinarith only [up,down,powt 300 349 (by decide),pow_nonneg tp.le 349]
  have g:t^2/2^85≤(roundsUsed Z v 6:ℝ):=by
    apply basic.trans ((le_trans _ (Nat.le_ceil _)): _≤(roundsUsed Z v 6:ℝ))
    gcongr
    linarith only [deep,root,pow_nonneg tp.le 149]
  have m:t^2/2^85≤(discountedRounds Z v 6:ℝ):=by
    apply basic.trans ((le_trans _ (Nat.le_ceil _)): _≤(discountedRounds Z v 6:ℝ))
    rw [←mul_assoc];gcongr
  have lm:t^2/2^85≤(l:ℝ):=by dsimp only [l];rw [Nat.cast_min];exact le_min g m
  nlinarith only [lm,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0≤(l:ℝ) by positivity),sq_nonneg t]
lemma previousWitness {n m ε H t:ℝ} (big:(2:ℝ)^100≤t) (eq:t^200=Real.log m)
    (nn:1≤n) (nm:n≤m) (ml:131072≤m) (root:m^3*ε=1)
    (ep:0<ε) (mh:m≤H) (cap:H≤m^2) (acc:H^2*ε=1):
    ∃v,t^298<v ∧ v≤2^85*t^298 ∧
      let Z:=3*t^200/4
      t^2/2^117≤ Real.log (effective n Z v ε 6) - Real.log (scale n v ε)+3*Real.log 2:=by
  obtain ⟨v,lo,hi,bad⟩:=actualOldDrop big eq nn nm ml root ep mh cap acc
  refine ⟨v,lo,hi,?_⟩
  intro Z
  have t1:1≤t:=by linarith only [big]
  have tp:=zero_lt_one.trans_le t1
  have zp:0<Z:=by dsimp only [Z];positivity
  have rates:=oldRates big lo.le
  change t^149≤tariff Z v ∧ _ at rates
  rcases rates with ⟨tar,pi,ra,upper⟩
  have all (k:ℝ)(l:tariff Z v≤k)(u:k≤rampTariff Z v):
      t^2/2^117≤Real.log (scale n (v-(2:ℝ)^6*k) ε)-Real.log (scale n v ε)+3*Real.log 2:=by
    apply bad
    · nlinarith only [tar,l,pow_nonneg tp.le 149]
    · nlinarith only [u,upper,pow_nonneg tp.le 200]
  have base:=oldRounds big lo.le hi
  let j:=min (roundsUsed Z v 6) (discountedRounds Z v 6)
  change t^2/2^117≤3*(j:ℝ)*Real.log 2 at base
  have hp:0<scale n v ε:=mul_pos (pow_pos (by norm_num) _) (zero_lt_one.trans_le nn)
  have direct:t^2/2^117≤Real.log ((2:ℝ)^(3*j)*scale n v ε)-Real.log (scale n v ε)+3*Real.log 2:=by
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) hp.ne',Real.log_pow];push_cast;linarith only [base,Real.log_two_gt_d9]
  have hdirect:t^2/2^117≤Real.log ((2:ℝ)^(3*roundsUsed Z v 6)*scale n v ε)-Real.log (scale n v ε)+3*Real.log 2:=by
    apply direct.trans
    gcongr <;> first | exact min_le_left .. | norm_num
  unfold effective
  split_ifs with below
  · rcases min_choice ((2:ℝ)^(3*j)*scale n v ε) _ with opt|opt <;> rw [opt]
    · exact direct
    · rcases min_choice (scale n (subPrice Z v 6) ε) _ with opt|opt <;> rw [opt]
      · exact all _ le_rfl (pi.trans ra)
      · rcases min_choice (scale n (v-(2:ℝ)^6*pilotTariff Z v) ε) _ with opt|opt <;> rw [opt]
        · exact all _ pi ra
        · exact all _ (pi.trans ra) le_rfl
  · exact hdirect
end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
