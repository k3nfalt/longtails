import LongTails.Proofs.SeparableLogisticIsotonic.LogisticPilotSource
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarAlternative
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeSupply
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open CalendarSource CalendarSource.PriceTree CalendarPrice LogisticRenewal.Motif LogisticRenewal.Motif.Ladder
local notation "cubeRoot" => CalendarPitch.pitch
def rampTariff (Z P:ℝ):=min (128*Z/RadixReserve.width Z P) (1024*(cubeRoot P)^2)

lemma widthRoom {Z P:ℝ} (z1:1≤Z) (p1:1≤P):1≤Z/RadixReserve.width Z P:=by
  have r1:1≤Real.sqrt P:=(Real.le_sqrt (by norm_num) (zero_le_one.trans p1)).mpr (by simpa using p1)
  have zp:=zero_lt_one.trans_le z1
  have rp:=zero_lt_one.trans_le r1
  have div:=div_le_self zp.le r1
  have log:=Real.log_le_sub_one_of_pos (div_pos zp rp)
  apply (one_le_div (zero_lt_one.trans_le (RadixReserve.positive _ _))).mpr
  unfold RadixReserve.width
  rcases le_total 0 (Real.log (Z/Real.sqrt P)) with h|h
  · rw [max_eq_right h];linarith only [log,div,z1]
  · rw [max_eq_left h];linarith only [z1]

lemma rampOne {x Q:ℝ} (x0:0≤x) (cap:x≤Q^3) (q16:16≤Q):
    rampBill x Q≤x+1024*Q^2-27:=by
  have qp:0<Q:=by linarith only [q16]
  have one:1≤Q:=by linarith only [q16]
  have low:1/2≤cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q16]
  have cp:0<cut Q:=by linarith only [low]
  have zz:=one_div_pos.mpr qp
  have small:=one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q16
  have neu:1≤(1+16*(1/Q))*(1-1/Q)^2:=by
    nlinarith only [zz.le,mul_le_mul_of_nonneg_left small zz.le,mul_nonneg zz.le (sq_nonneg (1/Q))]
  have bound:(x+2)/(cut Q)^2≤x+2+16*(x+2)/Q:=by
    apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
    have b:=mul_le_mul_of_nonneg_left neu (by linarith only [x0]:0≤x+2)
    unfold cut;convert b using 1 <;> ring
  have gap:(x+2)/Q≤2*Q^2:=by
    rw [div_le_iff₀ qp]
    nlinarith only [cap,pow_le_pow_left₀ (by norm_num:(0:ℝ)≤16) q16 3]
  unfold rampBill
  nlinarith only [bound,gap,one_le_pow₀ (n:=2) one,show 16*(x+2)/Q=16*((x+2)/Q) by ring]

attribute [local instance] Piece.ng Piece.ip
lemma rampLeaf {n P ε z Z:ℝ} {d:ℕ} (Y:Window n P ε z Z d) (top:P≤Z^2) {A x:ℝ}
    (x1:1≤x) (xc:x+5≤P) (a1:1≤A) (area:6*((P+1)*A)≤(2:ℝ)^(levels Z)):
    ∃B:Piece A x (Z^32) (Z^7),‖B.trace.axis‖^2≤x+(rampTariff Z P-26):=by
  obtain ⟨low,_,_,_,_,cf,_,virt⟩:=basic Y
  have Z1:1≤Z:=by linarith only [low]
  have Zp:=zero_lt_one.trans_le Z1
  have pp:0<P:=by linarith only [Y.floor,cf,low]
  have s1:= (exponents d).1
  have floor:4294967296*Z≤P:=by nlinarith only [Y.floor,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) s1) Zp.le,Zp.le]
  let w:=RadixReserve.width Z P
  have wp:=zero_lt_one.trans_le (RadixReserve.positive Z P)
  have small:rampTariff Z P≤128*Z:=(min_le_left _ _).trans (div_le_self (by positivity) (RadixReserve.positive _ _))
  have maxFee:x+rampTariff Z P-27≤Z^6:=by
    have bz:Z^3≤Z^6:=pow_le_pow_right₀ Z1 (by decide)
    nlinarith only [xc,top,small,bz,mul_le_mul_of_nonneg_right (show 256≤Z by linarith only [low]) (sq_nonneg Z),
      mul_nonneg Zp.le (sub_nonneg.mpr Z1)]
  by_cases radial:128*Z/w≤1024*(cubeRoot P)^2
  · obtain ⟨B,eq⟩:=CalendarNumbers.leaf virt x1 xc a1 area
    have rate:=CalendarPitch.radial low floor top
    have val:(2*cheapestRadix (P+5) (levels Z)+40)≤200*Z/w:=(le_div_iff₀ wp).mpr rate
    have old:=cheapestRadix_mono (show x+1+4≤P+5 by linarith only [xc]) (levels Z)
    have num:=cheapestRadix_ge (P+5) (levels Z)
    have base:128*Z/w=128*(Z/w):=by ring
    have more:200*Z/w=200*(Z/w):=by ring
    have less:CalendarPrice.fee x (levels Z)≤x+rampTariff Z P-27:=by
      change x+1+4+_≤x+min _ _-27
      rw [min_eq_left radial]
      nlinarith only [old,val,num,base,more,widthRoom Z1 (by linarith only [xc,x1]:1≤P)]
    have non:0≤x+rampTariff Z P-27:=by
      unfold CalendarPrice.fee at less
      linarith only [less,cheapestRadix_ge (x+1+4) (levels Z),x1]
    refine ⟨B,?_⟩;rw [eq];linarith only [contract low non maxFee less]
  · let Q:=cubeRoot P
    have cub:=CalendarPitch.cube pp
    have q16:16≤Q:=le_of_pow_le_pow_left₀ (n:=3) (by decide) (Real.rpow_nonneg pp.le _) (by rw [cub];nlinarith only [cf,low])
    have eqt:rampTariff Z P=1024*Q^2:=min_eq_right (le_of_not_ge radial)
    obtain ⟨B,eq⟩:=CalendarPitch.alternative virt le_rfl top x1 xc a1 area
    have bound:rampBill x Q≤x+rampTariff Z P-27:=by rw [eqt];apply rampOne (zero_le_one.trans x1) _ q16;rw [cub];linarith only [xc]
    have non:0≤x+rampTariff Z P-27:=by rw [eqt];nlinarith only [x1,pow_le_pow_left₀ (by norm_num:(0:ℝ)≤16) q16 2]
    refine ⟨B,?_⟩;rw [eq];linarith only [contract low non maxFee bound]

def pilotTariff (Z P : ℝ) := min (128*Z/RadixReserve.width Z P) (min (1024*(cubeRoot P)^2) (2^60*P^(6/11:ℝ)))

lemma pilotLeaf {n P ε z Z:ℝ} {d:ℕ} (Y:Window n P ε z Z d) (top:P≤Z^2) {A x:ℝ}
    (x1:1≤x) (xc:x+5≤P) (a1:1≤A) (area:6*((P+1)*A)≤(2:ℝ)^(levels Z)):
    ∃B:Piece A x (Z^32) (Z^7),‖B.trace.axis‖^2≤x+(pilotTariff Z P-26):=by
  have form : pilotTariff Z P = min (rampTariff Z P) (2^60*P^(6/11:ℝ)) := (min_assoc ..).symm
  by_cases old : rampTariff Z P ≤ 2^60*P^(6/11:ℝ)
  · rw [form,min_eq_left old]
    exact rampLeaf Y top x1 xc a1 area
  rw [form,min_eq_right (le_of_not_ge old)]
  have Z0 := (basic Y).1
  have zp : 0≤Z := by linarith only [Z0]
  have scaled := (lt_of_not_ge old).le.trans (min_le_left _ _)
  have full : 128*Z ≤ P := by
    have s := (exponents d).1
    nlinarith only [Y.floor,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) s) zp,zp]
  apply PilotBridge.atPrice Z0 top x1 xc a1 _ ((lt_of_not_ge old).trans_le (min_le_right _ _))
    (scaled.trans ((div_le_self (by positivity) (RadixReserve.positive _ _)).trans full))
  nlinarith only [area,mul_le_mul_of_nonneg_right (show x≤P by linarith only [xc]) (zero_le_one.trans a1)]

def tariff (Z P:ℝ):=min (128*Z/RadixReserve.width Z P) (min (1024*(cubeRoot P)^2) (min (2^60*P^(6/11:ℝ)) (2^94*Real.sqrt P)))

lemma tariff_form (Z P:ℝ):tariff Z P=min (pilotTariff Z P) (2^94*Real.sqrt P):=by
  simp only [tariff,pilotTariff,min_assoc]

lemma chosenLeaf {n P ε z Z:ℝ} {d:ℕ} (Y:Window n P ε z Z d) (top:P≤Z^2) {A x:ℝ}
    (x1:1≤x) (xc:x+5≤P) (a1:1≤A) (area:6*((P+1)*A)≤(2:ℝ)^(levels Z)):
    ∃B:Piece A x (Z^32) (Z^7),‖B.trace.axis‖^2≤x+(tariff Z P-26):=by
  rw [tariff_form]
  by_cases cheaper:pilotTariff Z P≤2^94*Real.sqrt P
  · rw [min_eq_left cheaper];exact pilotLeaf Y top x1 xc a1 area
  rw [min_eq_right (le_of_not_ge cheaper)]
  have strict:2^94*Real.sqrt P<2^60*P^(6/11:ℝ):=
    (lt_of_not_ge cheaper).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have low:0≤Z:=by linarith only [(basic Y).1]
  have paid:2^94*Real.sqrt P≤P:=by
    have l:pilotTariff Z P≤128*Z:=(min_le_left _ _).trans (div_le_self (by positivity) (RadixReserve.positive _ _))
    have s:1≤(2:ℝ)^d:=(exponents d).1
    nlinarith only [lt_of_not_ge cheaper,l,Y.floor,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) s) low,low]
  apply PilotBridge.squareLeaf (basic Y).1 top x1 xc a1 _ strict paid
  nlinarith only [area,mul_le_mul_of_nonneg_right (show x≤P by linarith only [xc]) (zero_le_one.trans a1)]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
