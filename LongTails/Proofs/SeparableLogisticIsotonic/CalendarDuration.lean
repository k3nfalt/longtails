import LongTails.Proofs.SeparableLogisticIsotonic.CalendarBanks
import LongTails.Proofs.SeparableLogisticIsotonic.Donor
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
noncomputable section
open CalendarPrice CalendarSource CentralUnits CutTree LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep
variable {n C ε z:ℝ} (X:Window n C ε z)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "V" => ((z^8)^3*q^2)
attribute [local instance] Bank.ng Bank.ip Bank.fd Bank.ft Bank.di

private lemma coefficient (d:ℕ): (4:ℝ)^d*2*(2:ℝ)^d*262144*2*8*2=(2:ℝ)^(3*d+24):=by
  rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,show 3*d+24=2*d+d+24 by omega,pow_add,pow_add]
  ring

include X in
lemma durationWith {P:ℝ} (d:ℕ) (ds:(d:ℝ)≤z/100)
    (bank:∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧
      W (q^8) (C-(d:ℝ)*(C/(256*levels z)))≤8*(z^8)^3*(B.trace.length:ℝ)):
    ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (131072*h) C≤(2:ℝ)^(3*d+24)*z^4868*(B.trace.length:ℝ):=by
  obtain ⟨B,price,run⟩:=bank
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  obtain ⟨raw,ql,_,t1,q1,fit,_⟩:=roots X
  let J:=levels z
  let v:=C-(d:ℝ)*(C/(256*(J:ℝ)))
  have jl:=index z1
  have jc:0<(J:ℝ):=by linarith only [jl.1,zp]
  have jp:0<J:=Nat.cast_pos.mp jc
  have room:16777216*(J:ℝ)≤C:=by linarith only [jl.2,X.floor,zp.le]
  have size:(d:ℝ)≤128*J:=by linarith only [ds,jl.1,zp.le]
  have f0:=pow_pos zp 4840
  have fp:=one_le_pow₀ (n:=4840) z1
  have q2:2≤q:=by
    have t2:2≤Real.exp (z/100):=by linarith only [Real.add_one_le_exp (z/100),X.large]
    have b:=pow_le_pow_right₀ t1.le (by decide:1≤12)
    rw [pow_one] at b
    exact t2.trans (b.trans ql)
  have q8:2≤q^8:=q2.trans (by simpa only [pow_one] using pow_le_pow_right₀ q1 (by decide:1≤8))
  obtain ⟨T,count,word⟩:=Donor.prepare jp fp ((mul_le_mul_of_nonneg_right q8 f0.le).trans raw.le) room (fit d ds) size
  have pre:h/z^4840=q^8:=(eq_div_iff f0.ne').mpr raw |>.symm
  rw [pre] at word
  have unit:0≤C/(256*(J:ℝ)):=div_nonneg (by linarith only [X.floor,zp]:0≤C) (by positivity)
  have id:128*(J:ℝ)*(C/(256*(J:ℝ)))=C/2:=by field_simp;ring
  have c1:1≤v:=by dsimp only [v];linarith only [mul_le_mul_of_nonneg_right size unit,id,X.floor,X.large]
  have wp:1≤W (q^8) v:=Nat.one_le_cast.mpr (Balance.one (one_le_pow₀ q1) c1)
  have size:(T:ℝ)≤W (q^8) v:=Nat.cast_le.mpr (maximum (pow_pos (zero_lt_one.trans_le q1) 8) T word)
  have paid:(T:ℝ)+1≤2*(8*(z^8)^3*B.trace.length):=by linarith only [size,wp,run]
  have cp:0<C:=by linarith only [X.floor,X.large]
  have s:0≤(4:ℝ)^d*(2*((2:ℝ)^d*(262144*C*z^4840))):=by positivity
  have cap:=mul_le_mul_of_nonneg_right X.top (show 0≤((4:ℝ)^d*2*(2:ℝ)^d*262144*2*8)*z^4864*(B.trace.length:ℝ) by positivity)
  refine ⟨B,price,count.trans ((mul_le_mul_of_nonneg_left paid s).trans ?_)⟩
  rw [←coefficient]
  convert cap using 1 <;> ring
include X in
lemma duration (rich:z^2≤C) : ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤C ∧
    W (131072*h) C≤(2:ℝ)^(3*rounds+24)*z^4868*(B.trace.length:ℝ):=by
  exact durationWith X rounds (by unfold rounds;norm_num;linarith only [X.large]) (banks X rich)
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
