import LongTails.Proofs.SeparableLogisticIsotonic.SquareLeaf
import LongTails.Proofs.SeparableLogisticIsotonic.RampAtom
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarDuration
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPurchase
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section
open CalendarNumbers CalendarPrice CalendarSource CutTree LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep
attribute [local instance] Piece.ng Piece.ip Piece.fd Bank.ng Bank.ip Bank.fd Bank.ft Bank.di
variable {n C ε z:ℝ} (X:Window n C ε z)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "V" => ((z^8)^3*q^2)
local notation "J" => levels z

include X in
lemma alternative {P a amplitude:ℝ} (src:C≤P) (cap:P≤z^2) (a1:1≤a) (ac:a+5≤C)
    (v1:1≤amplitude) (area:6*((C+1)*amplitude)≤(2:ℝ)^J):
    ∃B:Piece amplitude a (z^32) (z^7),‖B.trace.axis‖^2=rampBill a (pitch P)/(1-8/z^7)^2:=by
  let Q:=pitch P
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have pp:0<P:=by linarith only [X.floor,zp,src]
  have exactQ:Q^3=P:=cube pp
  have Q16:16≤Q:=le_of_pow_le_pow_left₀ (n:=3) (by decide) (Real.rpow_nonneg pp.le _) (by rw [exactQ];nlinarith only [src,X.large,X.floor])
  have qq:1≤Q:=by linarith only [Q16]
  have qp:=zero_lt_one.trans_le qq
  have upper:Q≤z^2:=le_trans (by simpa only [pow_one] using pow_le_pow_right₀ qq (by decide:1≤3)) (exactQ.le.trans cap)
  obtain ⟨room,rr,kk,count,heat,size,_⟩:=leafSize X ac v1 area
  refine rampAtom v1 (by linarith only [a1]) Q16 room rr kk count ?_ size ?_
  · apply le_trans _ heat
    exact mul_le_mul_of_nonneg_left (show 1+Q≤1+z^6 by linarith only [upper,pow_le_pow_right₀ z1 (by decide:2≤6)]) (pow_nonneg (pow_nonneg zp.le 7) 3)
  · have ref:=rampTotal (a:=a) (b:=0) (d:=0) (f:=0) Q16 (by linarith only [a1]) (by rw [exactQ];linarith only [src,ac])
    have zero:0≤rampBill 0 Q:=by unfold rampBill;positivity
    have sq:=pow_le_pow_left₀ qp.le upper 2
    have z24:=pow_le_pow_right₀ z1 (by decide:2≤4)
    have lim:=mul_le_mul_of_nonneg_right (show 13000≤z by linarith only [X.large]) (pow_nonneg zp.le 4)
    nlinarith only [ref,zero,sq,cap,src,ac,z24,lim,pow_le_pow_right₀ z1 (by decide:5≤32)]

include X in
lemma pilotPriced {P:ℝ} (src:C≤P) (low:4294967296*z≤P) (cap:P≤z^2) {d:ℕ}
    (pos:1≤d) (ds:(d:ℝ)≤z/100) (spent:discounted z C d+pilotSpare z P≤P):
    ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (131072*h) C≤(2:ℝ)^(3*d+24)*z^4868*B.trace.length:=by
  let v:=discounted z C d
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have p16:16≤P:=by linarith only [low,X.large]
  have high:P≤2*z^4:=by linarith only [cap,pow_le_pow_right₀ z1 (by decide:2≤4),pow_nonneg zp.le 4]
  obtain ⟨half,extra⟩:=coin X.large X.floor pos ds
  apply durationWith X d ds
  have form : pilotSpare z P = min (min (1024*z/RadixReserve.width z P) (4096*(pitch P)^2)) (2^62*P^(6/11:ℝ)) := (min_assoc ..).symm
  rw [form] at spent
  by_cases old : min (1024*z/RadixReserve.width z P) (4096*(pitch P)^2) ≤ 2^62*P^(6/11:ℝ)
  · rw [min_eq_left old] at spent
    by_cases radix:1024*z/RadixReserve.width z P≤4096*(pitch P)^2
    · change v+min _ _≤P at spent
      rw [min_eq_left radix] at spent
      apply banksWith X half extra (fun a=>CalendarPrice.fee a J/(1-8/z^7)^2)
      · intro a a1 ac v1 area
        obtain ⟨B,amount⟩:=leaf X a1 ac v1 area
        exact ⟨B,amount.le⟩
      · intro a b d e a1 b1 d1 e1 sum
        rw [←add_div,←add_div,←add_div]
        exact shield X.large p16 high (feeSum X.large low cap a1 b1 d1 e1 sum spent)
    · change v+min _ _≤P at spent
      rw [min_eq_right (le_of_not_ge radix)] at spent
      let Q:=pitch P
      have pp:0<P:=by linarith only [p16]
      have eq:Q^3=P:=cube pp
      have qq:16≤Q:=le_of_pow_le_pow_left₀ (n:=3) (by decide) (Real.rpow_nonneg pp.le _) (by rw [eq];nlinarith only [low,X.large])
      apply banksWith X half extra (fun a=>rampBill a Q/(1-8/z^7)^2)
      · intro a a1 ac v1 area
        obtain ⟨B,amount⟩:=alternative X src cap a1 ac v1 area
        exact ⟨B,amount.le⟩
      · intro a b d e a1 b1 d1 e1 sum
        rw [←add_div,←add_div,←add_div]
        apply shield X.large p16 high
        change a+b+d+e=v+27 at sum
        change v+4096*Q^2≤P at spent
        have square:256≤Q^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤16) qq 2]
        have grant:a+b+d+e≤Q^3:=by rw [eq];linarith only [spent,square,sum]
        linarith only [rampTotal qq (by linarith only [a1,b1,d1,e1]:0≤a+b+d+e) grant,sum,spent,square]
  · rw [min_eq_right (le_of_not_ge old)] at spent
    have radial := (lt_of_not_ge old).trans_le (min_le_right _ _)
    have smaller : 2^60*P^(6/11:ℝ)<1024*(pitch P)^2 := by linarith only [radial]
    have vn : 0≤v := by linarith only [half,X.floor,zp]
    have paid : 2^60*P^(6/11:ℝ)≤P := by
      change v+2^62*P^(6/11:ℝ)≤P at spent
      linarith only [spent,vn,Real.rpow_nonneg (by linarith only [p16] : 0≤P) (6/11:ℝ)]
    apply banksWith X half extra (fun a => a+(2^60*P^(6/11:ℝ)-26))
    · intro a a1 ac v1 area
      apply PilotBridge.atPrice X.large cap a1 (ac.trans src) v1 _ smaller paid
      nlinarith only [area,mul_le_mul_of_nonneg_right (show a≤C by linarith only [ac]) (zero_le_one.trans v1)]
    · intro a b e f _ _ _ _ sum
      change a+b+e+f=v+27 at sum
      change v+2^62*P^(6/11:ℝ)≤P at spent
      linarith only [sum,spent]


include X in
lemma priced {P:ℝ} (src:C≤P) (low:4294967296*z≤P) (cap:P≤z^2) {d:ℕ}
    (pos:1≤d) (ds:(d:ℝ)≤z/100) (spent:discounted z C d+spare z P≤P):
    ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (131072*h) C≤(2:ℝ)^(3*d+24)*z^4868*B.trace.length:=by
  rw [spare_form] at spent
  by_cases cheaper:pilotSpare z P≤2^96*Real.sqrt P
  · rw [min_eq_left cheaper] at spent
    exact pilotPriced X src low cap pos ds spent
  rw [min_eq_right (le_of_not_ge cheaper)] at spent
  have z0:0<z:=by linarith only [X.large]
  have cp:0<C:=by linarith only [X.floor,z0]
  obtain ⟨half,extra⟩:=coin X.large X.floor pos ds
  have small:pilotSpare z P≤2^62*P^(6/11:ℝ):=(min_le_right _ _).trans (min_le_right _ _)
  have strict:2^94*Real.sqrt P<2^60*P^(6/11:ℝ):=by linarith only [lt_of_not_ge cheaper,small]
  have paid:2^94*Real.sqrt P≤P:=by linarith only [spent,half,cp,Real.sqrt_nonneg P]
  apply durationWith X d ds
  apply banksWith X half extra (fun a=>a+(2^94*Real.sqrt P-26))
  · intro a a1 ac v1 area
    apply PilotBridge.squareLeaf X.large cap a1 (ac.trans src) v1 _ strict paid
    nlinarith only [area,mul_le_mul_of_nonneg_right (show a≤C by linarith only [ac]) (zero_le_one.trans v1)]
  · intro a b e f _ _ _ _ sum
    change a+b+e+f=discounted z C d+27 at sum
    linarith only [sum,spent]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
