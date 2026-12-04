import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeAmplitude
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarBanks
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open CalendarSource CalendarSource.PriceTree CalendarPrice
variable {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d)
local notation "s" => ((2:ℝ)^d)
local notation "powerCost" => ((10:ℝ)^d)
local notation "J" => (levels Z)
def roundsUsed (Z C:ℝ) (d:ℕ):ℕ:=⌈256*(levels Z:ℝ)*(2:ℝ)^d*(39+4*Real.sqrt C+4*levels Z)/C⌉₊
def sourcePrice (Z C:ℝ) (d:ℕ):=C-(roundsUsed Z C d:ℝ)*(C/(256*levels Z))
local notation "v" => sourcePrice Z C d
local notation "fee" => (14+4*Real.sqrt C+4*(J:ℝ))

lemma contract {Z x y:ℝ} (big:10000000000≤Z) (non:0≤y) (small:y≤Z^6) (le:x≤y):
    x/(1-8/Z^7)^2≤y+1:=by
  have z1:1≤Z:=by linarith only [big]
  have zp:=zero_lt_one.trans_le z1
  have hpow:16*(y+1)≤Z^7:=by nlinarith only [small,one_le_pow₀ (n:=6) z1,mul_le_mul_of_nonneg_right (show 32≤Z by linarith only [big]) (pow_nonneg zp.le 6)]
  have seven:=pow_pos zp 7
  have root:0<1-8/Z^7:=sub_pos.mpr ((div_lt_one seven).mpr (by linarith only [hpow,non]))
  have loss:16/Z^7*(y+1)≤1:=by rw [div_mul_eq_mul_div,div_le_one seven];exact hpow
  have bound:1-16/Z^7≤(1-8/Z^7)^2:=by nlinarith only [sq_nonneg (8/Z^7),show 16/Z^7=2*(8/Z^7) by ring]
  apply (div_le_iff₀ (sq_pos_of_pos root)).mpr
  nlinarith only [le,loss,mul_le_mul_of_nonneg_right bound (show 0≤y+1 by linarith only [non])]

attribute [local instance] Piece.ng Piece.ip
include X in
lemma leaf {A u:ℝ} (u1:1≤u) (uc:u+5≤C) (a1:1≤A) (area:6*((C+1)*A)≤(2:ℝ)^J):
    ∃B:Piece A u (Z^32) (Z^7),‖B.trace.axis‖^2≤u+fee:=by
  obtain ⟨low,_,_,_,_,_,_,virt⟩:=basic X
  obtain ⟨B,eq⟩:=CalendarNumbers.leaf virt u1 uc a1 area
  have f:=fee_bound J uc
  have z1:1≤Z:=by linarith only [low]
  have zp:=zero_lt_one.trans_le z1
  have cp:0≤C:=by linarith only [u1,uc]
  have sq:Real.sqrt C≤2*Z^2:=by
    nlinarith only [Real.sqrt_nonneg C,Real.sq_sqrt cp,virt.top,sq_nonneg Z,sq_nonneg (Real.sqrt C-2*Z^2),
      mul_nonneg (Real.sqrt_nonneg C) (sq_nonneg Z)]
  have power (i:ℕ)(hi:i≤4): Z^i≤Z^4:=pow_le_pow_right₀ z1 hi
  have cut:u+13+4*Real.sqrt C+4*(J:ℝ)≤Z^6:=by
    have two:=mul_le_mul_of_nonneg_right (show 100≤Z^2 by nlinarith only [low,sq_nonneg (Z-1)]) (pow_nonneg zp.le 4)
    nlinarith only [uc,virt.top,sq,(index z1).2,power 2 (by decide),power 1 (by decide),one_le_pow₀ (n:=4) z1,two]
  have non:0≤u+13+4*Real.sqrt C+4*(J:ℝ):=by linarith only [u1,Real.sqrt_nonneg C,Nat.cast_nonneg (α:=ℝ) J]
  refine ⟨B,?_⟩
  rw [eq]
  linarith only [contract low non cut f]

include X in
lemma reserve :
    C/2≤v ∧ v+5*d≤C-5 ∧ 16+v+s*(fee+9)≤C ∧
    (roundsUsed Z C d:ℝ)≤Z/100 ∧ 16777216*(J:ℝ)≤C:=by
  obtain ⟨low,lg,zz,_,_,cf,_,_⟩:=basic X
  obtain ⟨s1,ds,_,s3⟩:=exponents d
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have Z1:=z1.trans zz
  have sp:=zero_lt_one.trans_le s1
  have Zp:=zp.trans_le zz
  have cp:0<C:=by linarith only [cf,low]
  have jl:=index Z1
  have jp:0<(J:ℝ):=by linarith only [jl.1,Zp]
  have sq:=Real.sq_sqrt cp.le
  have sZ:1≤s*Z:=one_le_mul_of_one_le_of_one_le s1 Z1
  have s2:1≤s^2:=one_le_pow₀ s1
  have sz:8388608*s≤Real.sqrt C:=by
    apply (Real.le_sqrt (by positivity) cp.le).mpr
    nlinarith only [X.floor,mul_le_mul_of_nonneg_right (show 4096≤Z by linarith only [low]) (sq_nonneg s)]
  have bigC:17179869184*s*Z≤C:=by
    nlinarith only [X.floor,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 sp.le) Zp.le]
  have costZ:256*(J:ℝ)*s*(39+4*Real.sqrt C+4*J)/C≤Z/200:=by
    rw [div_le_iff₀ cp]
    have jz:39+4*Real.sqrt C+4*J≤39+4*Real.sqrt C+28*Z:=by linarith only [jl.2]
    have jcap:=mul_le_mul jl.2 jz (show 0≤39+4*Real.sqrt C+4*J by positivity) (by positivity:0≤7*Z)
    have debit:=mul_le_mul_of_nonneg_left jcap (show 0≤256*s by positivity)
    have root:=mul_le_mul_of_nonneg_right sz (mul_nonneg Zp.le (Real.sqrt_nonneg C))
    have bound:=mul_le_mul_of_nonneg_right bigC Zp.le
    have zz':s*Z≤s*Z^2:=by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Z1 Zp.le) sp.le]
    nlinarith only [debit,root,bound,zz',congrArg (fun x:ℝ=>Z*x) sq,mul_nonneg Zp.le cp.le]
  have tiny:(roundsUsed Z C d:ℝ)≤Z/100:=by
    have cut:=Nat.ceil_lt_add_one (show 0≤256*(J:ℝ)*s*(39+4*Real.sqrt C+4*J)/C by positivity)
    change (roundsUsed Z C d:ℝ)<_ at cut
    linarith only [cut,costZ,low]
  have rp:0≤(roundsUsed Z C d:ℝ):=Nat.cast_nonneg _
  let U:=C/(256*(J:ℝ))
  have up:0<U:=div_pos cp (by positivity)
  have id:128*(J:ℝ)*U=C/2:=by dsimp [U];field_simp;ring
  have half: C/2≤v:=by
    change C/2≤C-(roundsUsed Z C d:ℝ)*U
    nlinarith only [mul_le_mul_of_nonneg_right (show (roundsUsed Z C d:ℝ)≤128*J by linarith only [tiny,jl.1,Zp]) up.le,id]
  have spend:=Nat.le_ceil (256*(J:ℝ)*s*(39+4*Real.sqrt C+4*J)/C)
  change _≤(roundsUsed Z C d:ℝ) at spend
  have purchased:=(div_le_iff₀ cp).mp spend
  have paid:s*(23+4*Real.sqrt C+4*J+16)≤(roundsUsed Z C d:ℝ)*U:=by
    dsimp [U];rw [mul_div_assoc',le_div_iff₀ (by positivity)]
    nlinarith only [purchased]
  change C/2≤v ∧ C-(roundsUsed Z C d:ℝ)*U+5*d≤C-5 ∧ 16+(C-(roundsUsed Z C d:ℝ)*U)+s*(fee+9)≤C ∧ _
  refine ⟨half,?_,?_,tiny,by linarith only [cf,jl.2,Zp]⟩
  · nlinarith only [paid,ds,s1,mul_nonneg sp.le (Real.sqrt_nonneg C),mul_nonneg sp.le jp.le]
  · nlinarith only [paid,s1]

include X in
lemma roundsBound (rich:z^2≤C):roundsUsed Z C d≤1048576*10^d:=by
  obtain ⟨low,lg,zz,_,_,cf,_,_⟩:=basic X
  obtain ⟨s1,ds,_,s3⟩:=exponents d
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have Z1:=z1.trans zz
  have sp:=zero_lt_one.trans_le s1
  have Zp:=zp.trans_le zz
  have cp:0<C:=by linarith only [cf,low]
  have jl:=index Z1
  have jp:0<(J:ℝ):=by linarith only [jl.1,Zp]
  have zu:z≤Real.sqrt C:=(Real.le_sqrt zp.le cp.le).mpr rich
  have jz:(J:ℝ)≤s*z:=by linarith only [jl.2,X.width,Zp]
  have jr:(J:ℝ)≤s*Real.sqrt C:=jz.trans (mul_le_mul_of_nonneg_left zu sp.le)
  have sq:=Real.sq_sqrt cp.le
  have coin:256*s*(23+4*Real.sqrt C+4*J+16)*(J:ℝ)≤1048576*powerCost*C:=by
    have rt:1≤Real.sqrt C:=z1.trans zu
    have one:1≤s*Real.sqrt C:=one_le_mul_of_one_le_of_one_le s1 rt
    have root:Real.sqrt C≤s*Real.sqrt C:=le_mul_of_one_le_left (Real.sqrt_nonneg _) s1
    have top:23+4*Real.sqrt C+4*J+16≤48*(s*Real.sqrt C):=by linarith only [jr,root,one]
    have budget:=mul_le_mul top jr jp.le (show 0≤48*(s*Real.sqrt C) by positivity)
    have enlarged:=mul_le_mul_of_nonneg_left budget (show 0≤256*s by positivity)
    nlinarith only [enlarged,mul_le_mul_of_nonneg_right s3 cp.le,show s^3*(Real.sqrt C)^2=s^3*C by rw [sq],mul_nonneg (pow_nonneg (by norm_num:(0:ℝ)≤10) d) cp.le]
  have fixedN:roundsUsed Z C d≤1048576*10^d:=by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ cp];push_cast;nlinarith only [coin]
  exact fixedN

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
