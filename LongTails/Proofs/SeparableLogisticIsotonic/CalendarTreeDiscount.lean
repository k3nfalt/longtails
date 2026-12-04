import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeTariff
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeExecution
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarCutRatio
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource CalendarSource.PriceTree CalendarPrice CutTree
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
variable {n P ε z Z:ℝ} {d:ℕ} (Y:Window n P ε z Z d)
local notation "s" => ((2:ℝ)^d)
def subPrice (Z P:ℝ) (d:ℕ):=P-(2:ℝ)^d*tariff Z P
local notation "u" => subPrice Z P d

include Y in
lemma shiftedWindow {F:ℝ} (huge:128≤F) (small:F≤128*Z) (large:17179869184*s^2*Z≤P) :
    128≤F ∧ 64*(s*F)≤P ∧ (P-s*F)≤P ∧ P≤2*(P-s*F) ∧
    Window n (P-s*F) ε z Z d:=by
  obtain ⟨low,_,_,_,_,cf,_,_⟩:=basic Y
  have z1:1≤Z:=by linarith only [low]
  have zp:=zero_lt_one.trans_le z1
  have p1:1≤P:=by linarith only [low,cf]
  have pp:=zero_lt_one.trans_le p1
  have s1:1≤s:=one_le_pow₀ (by norm_num)
  have sp:=zero_lt_one.trans_le s1
  have little:=mul_le_mul_of_nonneg_left small sp.le
  have mono:s*Z≤s^2*Z:=by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 sp.le) zp.le]
  have down:(P-s*F)≤P:=sub_le_self _ (mul_nonneg sp.le (by linarith only [huge]))
  have floor:8589934592*s^2*Z≤P-s*F:=by nlinarith only [large,little,mono,mul_nonneg sp.le zp.le]
  have paid:64*(s*F)≤P:=by nlinarith only [little,large,mono,mul_nonneg sp.le zp.le]
  exact ⟨huge,paid,down,by nlinarith only [paid,pp.le],{Y with floor:=floor,top:=down.trans Y.top}⟩
include Y in
lemma discounted (large:17179869184*s^2*Z≤P) :
    128≤tariff Z P ∧ 64*(s*tariff Z P)≤P ∧ u≤P ∧ P≤2*u ∧
    Window n u ε z Z d:=by
  obtain ⟨low,_,_,_,_,cf,_,_⟩:=basic Y
  have z1:1≤Z:=by linarith only [low]
  have p1:1≤P:=by linarith only [low,cf]
  have huge:128≤tariff Z P:=by
    apply le_min
    · nlinarith only [widthRoom z1 p1,show 128*Z/RadixReserve.width Z P=128*(Z/RadixReserve.width Z P) by ring]
    · apply le_min
      · have root:1≤CalendarPitch.pitch P:=Real.one_le_rpow p1 (by norm_num)
        nlinarith only [one_le_pow₀ (n:=2) root]
      · apply le_min
        · nlinarith only [Real.one_le_rpow p1 (by norm_num : (0:ℝ)≤6/11)]
        · nlinarith only [(Real.le_sqrt (by norm_num : (0:ℝ)≤1) (zero_le_one.trans p1)).mpr (by simpa using p1)]
  have small:tariff Z P≤128*Z:=(min_le_left _ _).trans (div_le_self (by positivity) (RadixReserve.positive _ _))
  exact shiftedWindow Y huge small large

include Y in
lemma shiftedRatio (large:17179869184*s^2*Z≤P) (cap:P≤Z^2):
    scale n u ε≤16*Real.exp (4096*(Real.log Z)^2+65536*(s*tariff Z P*Z/P)*Real.sqrt (Z/P))*scale n P ε:=by
  obtain ⟨lo,paid,_,_,X⟩:=discounted Y large
  obtain ⟨low,_,_,_,_,_,nm,virt⟩:=basic Y
  have zp:0<Z:=by linarith only [low]
  have m1:1≤Real.exp Z:=Real.one_le_exp_iff.mpr zp.le
  have n1:1≤n:=by rw [←Real.exp_log Y.pop,←Y.log];apply Real.one_le_exp_iff.mpr;linarith only [Y.large]
  have lowP:8589934592*Z≤P:=by
    nlinarith only [large,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) (one_le_pow₀ (by norm_num:(1:ℝ)≤2):1≤s)) zp.le,zp.le]
  have bound:=CalendarPitch.cutoffBoundFor virt m1 lowP cap (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith only [lo]:0≤tariff Z P)) paid
  have c1:1≤u:=by linarith only [(basic X).2.2.2.2.2.1,low]
  obtain ⟨mh,cross,_⟩:=Balance.crossing m1 c1 Y.acc
  have transfer:=PrecisionInterior.trial n1 c1 Y.acc (nm.trans mh) cross
  have ratio:=(compare Y).2.1
  have e:=Real.exp_pos (4096*(Real.log Z)^2+65536*(s*tariff Z P*Z/P)*Real.sqrt (Z/P))
  change scale (Real.exp Z) u ε≤4*_*scale (Real.exp Z) P ε at bound
  nlinarith only [bound,transfer,mul_le_mul_of_nonneg_left ratio e.le]

attribute [local instance] Realization.ft Realization.di Realization.ng Realization.ip Realization.fd
lemma shiftedHardAt {p:Params} {P z Z F:ℝ} {d:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (large:17179869184*((2:ℝ)^d)^2*Z≤P) (cap:P≤Z^2)
    (pay:tariff Z P≤F) (small:F≤128*Z)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*scale (p.n:ℝ) ((P-(2:ℝ)^d*F)) p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  have lo:128≤F:=(discounted Y large).1.trans pay
  obtain ⟨_,_,down,twice,X⟩:=shiftedWindow Y lo small large
  obtain ⟨low,_,_,_,_,cf,_,_⟩:=basic X
  have Z1:1≤Z:=by linarith only [low]
  let D:ℝ:=2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)
  have D8:8192≤D:=by
    have bin:2^(13:ℕ)≤(2:ℝ)^(2^d+20:ℕ):=pow_le_pow_right₀ (by norm_num) ((by decide:13≤20).trans (Nat.le_add_left 20 _))
    exact (by norm_num:(8192:ℝ)≤2^(13:ℕ)).trans (bin.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ Z1)))
  apply executeWith X down Y.top D8 _ ex he rp yp step fund
  have s1:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
  have len:=mul_le_mul_of_nonneg_left lo (zero_le_one.trans s1)
  have u1:1≤(P-(2:ℝ)^d*F):=by linarith only [cf,low]
  have run:=bankFor X down twice Y.top (show (P-(2:ℝ)^d*F)/2≤(P-(2:ℝ)^d*F) by linarith only [u1])
    (show (P-(2:ℝ)^d*F)+5*(d:ℝ)≤P-5 by nlinarith only [len,(exponents d).2.1,s1])
    (show 16+(P-(2:ℝ)^d*F)+(2:ℝ)^d*((tariff Z P-26)+9)≤P by nlinarith only [s1,mul_le_mul_of_nonneg_left pay (zero_le_one.trans s1)])
    (fun _=>chosenLeaf Y cap)
  have fixed:=durationFor X 0 (by push_cast;linarith only [low]) (by simpa only [Nat.cast_zero,zero_mul,sub_zero] using run)
  obtain ⟨B,len,price⟩:=fixed
  refine ⟨B,?_,price⟩
  dsimp only [D]
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using len

def discountedRounds (Z P:ℝ) (d:ℕ):ℕ:=⌈256*(levels Z:ℝ)*((2:ℝ)^d*tariff Z P)/P⌉₊

include Y in
lemma chargedStrip (upper:P*Real.log z≤z^2)
    (lower:z^2≤P*Real.log z*(1+Real.log (Real.log z))):
    discountedRounds Z P d≤⌈(8192:ℝ)*s^3*Real.log z⌉₊:=by
  obtain ⟨low,_,zz,_,_,cf,_,_⟩:=basic Y
  have zp:0<z:=by linarith only [Y.large]
  have Zp:=zp.trans_le zz
  have pp:0<P:=by linarith only [low,cf]
  have l1:1≤Real.log z:=by rw [Real.le_log_iff_exp_le zp];linarith only [Y.large,Real.exp_one_lt_d9]
  have lp:=zero_lt_one.trans_le l1
  have root:=Real.sqrt_pos.mpr pp
  have ratio:Real.sqrt P*Real.sqrt (Real.log z)≤Z:=by
    rw [←Real.sqrt_mul pp.le,Real.sqrt_le_iff]
    exact ⟨Zp.le,upper.trans (pow_le_pow_left₀ zp.le zz 2)⟩
  have log:Real.log (Real.sqrt (Real.log z))≤Real.log (Z/Real.sqrt P):=Real.log_le_log (Real.sqrt_pos.mpr lp) ((le_div_iff₀ root).mpr (by linarith only [ratio,mul_comm (Real.sqrt P) (Real.sqrt (Real.log z))]))
  rw [Real.log_sqrt lp.le] at log
  have w:1+Real.log (Real.log z)≤8*RadixReserve.width Z P:=by
    unfold RadixReserve.width
    linarith only [log,le_max_right (0:ℝ) (Real.log (Z/Real.sqrt P))]
  have wp:=zero_lt_one.trans_le (RadixReserve.positive Z P)
  have cap:z^2≤8*(P*Real.log z)*RadixReserve.width Z P:=by nlinarith only [lower,mul_le_mul_of_nonneg_left w (mul_pos pp lp).le]
  have Zs:32^2*Z^2≤s^2*z^2:=by nlinarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num:0≤(32:ℝ)) Zp.le) Y.width 2]
  have debit:=mul_le_mul_of_nonneg_left cap (sq_nonneg s)
  have cash:Z^2≤s^2*(P*Real.log z)*RadixReserve.width Z P/128:=by nlinarith only [Zs,debit]
  apply Nat.ceil_mono
  have small:=mul_le_mul_of_nonneg_left (show tariff Z P≤128*Z/RadixReserve.width Z P from min_le_left ..) (show 0≤256*(levels Z:ℝ)*s by positivity)
  have level:=mul_le_mul_of_nonneg_right (index (by linarith only [low]:1≤Z)).2 (show 0≤256*s*(128*Z/RadixReserve.width Z P) by positivity)
  rw [div_le_iff₀ pp]
  change 256*(levels Z:ℝ)*(s*tariff Z P)≤_
  apply le_trans (b:=256*(7*Z)*s*(128*Z/RadixReserve.width Z P))
  · nlinarith only [small,level]
  · rw [mul_div_assoc',div_le_iff₀ wp]
    nlinarith only [mul_le_mul_of_nonneg_left cash (pow_nonneg (by norm_num:(0:ℝ)≤2) d),
      mul_nonneg (pow_nonneg (pow_nonneg (by norm_num:(0:ℝ)≤2) d) 3) (mul_nonneg (mul_pos pp lp).le wp.le)]

lemma compressedHard {p:Params} {P z Z:ℝ} {d:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (large:17179869184*((2:ℝ)^d)^2*Z≤P) (cap:P≤Z^2)
    (cheap:discountedRounds Z P d≤roundsUsed Z P d)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*
      (2^(3*discountedRounds Z P d)*scale (p.n:ℝ) P p.ε)*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let m:=discountedRounds Z P d
  let J:=levels Z
  let unit:=P/(256*J)
  let v:=P-(m:ℝ)*unit
  let D:ℝ:=2^(3*m+2^d+20)*Z^(200*10^d+8*(2^d-1):ℕ)
  obtain ⟨low,_,_,_,_,cf,_,_⟩:=basic Y
  have pp:0<P:=by linarith only [low,cf]
  have Z1:1≤Z:=by linarith only [low]
  have jp:0<(J:ℝ):=by linarith only [(index Z1).1,low]
  have uc:0<unit:=div_pos pp (by positivity)
  have s1:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
  have reserve':=reserve Y
  have little:(m:ℝ)≤roundsUsed Z P d:=by exact_mod_cast cheap
  have half:P/2≤v:=by
    change P/2≤P-(m:ℝ)*unit
    exact reserve'.1.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right little uc.le) P)
  have buy:((2:ℝ)^d*tariff Z P)≤(m:ℝ)*unit:=by
    have pay:=Nat.le_ceil (256*(J:ℝ)*((2:ℝ)^d*tariff Z P)/P)
    change _≤(m:ℝ) at pay
    dsimp only [unit]
    rw [mul_div_assoc',le_div_iff₀ (by positivity)]
    nlinarith only [(div_le_iff₀ pp).mp pay]
  have fee:128≤tariff Z P:=(discounted Y large).1
  have cash:=mul_le_mul_of_nonneg_left fee (zero_le_one.trans s1)
  have bank:=bankFor Y le_rfl (by linarith only [pp]) Y.top half
    (show v+5*d≤P-5 by dsimp only [v];linarith only [buy,cash,(exponents d).2.1,s1])
    (show 16+v+(2:ℝ)^d*((tariff Z P-26)+9)≤P by dsimp only [v];nlinarith only [buy,s1])
    (fun _=>chosenLeaf Y cap)
  obtain ⟨B,len,price⟩:=durationFor Y m (little.trans reserve'.2.2.2.1) bank
  have D8:8192≤D:=by
    have bin:2^(13:ℕ)≤(2:ℝ)^(3*m+2^d+20:ℕ):=pow_le_pow_right₀ (by norm_num) ((by decide:13≤20).trans (Nat.le_add_left 20 _))
    exact (by norm_num:(8192:ℝ)≤2^(13:ℕ)).trans (bin.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ Z1)))
  refine executeWith Y le_rfl Y.top D8 ?_ ex he rp yp step ?_
  · refine ⟨B,?_,price⟩
    simpa only [D,mul_assoc,mul_left_comm,mul_comm] using len
  · dsimp only [D]
    rw [show 3*m+2^d+20=3*m+(2^d+20) by omega,pow_add]
    simpa only [m,mul_assoc,mul_left_comm,mul_comm] using fund

def effective (n Z P ε:ℝ) (d:ℕ):ℝ:=
  let g:=roundsUsed Z P d
  let a:=fun k:ℕ=>(2:ℝ)^(3*k)*scale n P ε
  if P≤Z^2 then min (a (min g (discountedRounds Z P d))) (min (scale n (subPrice Z P d) ε) (min (scale n (P-(2:ℝ)^d*pilotTariff Z P) ε) (scale n (P-(2:ℝ)^d*rampTariff Z P) ε))) else a g

lemma pairedHard {p:Params} {P z Z:ℝ} {d:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (large:17179869184*((2:ℝ)^d)^2*Z≤P)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*effective p.n Z P p.ε d*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let a:=fun k:ℕ=>(2:ℝ)^(3*k)*scale p.n P p.ε
  let g:=roundsUsed Z P d
  let k:=discountedRounds Z P d
  let B:=fun v:ℝ=>⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*v*p.ε)⌋₊
  have old (ok:T≤B (a g)):T≤⌊1/(lossFactor Z P d*scale p.n P p.ε*p.ε)⌋₊:=by
    unfold lossFactor
    rw [show 3*roundsUsed Z P d+2^d+20=3*roundsUsed Z P d+(2^d+20) by omega,pow_add]
    simpa only [a,g,B,mul_assoc,mul_left_comm,mul_comm] using ok
  let current:=scale (p.n:ℝ) (subPrice Z P d) p.ε
  let middle:=scale (p.n:ℝ) (P-(2:ℝ)^d*pilotTariff Z P) p.ε
  let previous:=scale (p.n:ℝ) (P-(2:ℝ)^d*rampTariff Z P) p.ε
  by_cases cap:P≤Z^2
  · have allow:T≤B (min (a (min g k)) (min current (min middle previous))):=by simpa only [effective,ite_eq_left cap] using fund
    by_cases left:a (min g k)≤min current (min middle previous)
    · rw [min_eq_left left] at allow
      rcases le_total g k with before|after
      · rw [min_eq_left before] at allow
        exact budgetHard Y ex he rp yp step (old allow)
      · rw [min_eq_right after] at allow
        exact compressedHard Y large cap after ex he rp yp step allow
    · rw [min_eq_right (le_of_not_ge left)] at allow
      have lo:= (basic Y).1
      have free:=div_le_self (show 0≤128*Z by linarith only [lo]) (RadixReserve.positive Z P)
      have mid:tariff Z P≤pilotTariff Z P:=by rw [tariff_form];exact min_le_left ..
      have compare:pilotTariff Z P≤rampTariff Z P:=by unfold pilotTariff rampTariff;rw [←min_assoc];exact min_le_left ..
      rcases le_total current (min middle previous) with near|far
      · rw [min_eq_left near] at allow
        exact shiftedHardAt Y large cap le_rfl ((min_le_left _ _).trans free) ex he rp yp step allow
      · rw [min_eq_right far] at allow
        rcases le_total middle previous with new|old
        · rw [min_eq_left new] at allow
          exact shiftedHardAt Y large cap mid ((min_le_left _ _).trans free) ex he rp yp step allow
        · rw [min_eq_right old] at allow
          exact shiftedHardAt Y large cap (mid.trans compare) ((min_le_left _ _).trans free) ex he rp yp step allow
  · exact budgetHard Y ex he rp yp step (old (by simpa only [effective,ite_eq_right cap] using fund))

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
