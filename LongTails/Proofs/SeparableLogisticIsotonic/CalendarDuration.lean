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
lemma duration : ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤C ∧
    W (131072*h) C ≤ (2:ℝ)^(3*rounds+24)*z^4868*(B.trace.length:ℝ):=by
  obtain ⟨B,price,run⟩:=banks X
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  obtain ⟨raw,ql,_,t1,q1,fit,_⟩:=roots X
  obtain ⟨jp,lo,_,room,ds⟩:=reserve X.large X.floor
  have f0:=pow_pos zp 4840
  have fp:=one_le_pow₀ (n:=4840) z1
  have q2:2≤q:=by
    have t2:2≤Real.exp (z/100):=by linarith only [Real.add_one_le_exp (z/100),X.large]
    have b:=pow_le_pow_right₀ t1.le (by decide:1≤12)
    rw [pow_one] at b
    exact t2.trans (b.trans ql)
  have q8:2≤q^8:=q2.trans (by simpa only [pow_one] using pow_le_pow_right₀ q1 (by decide:1≤8))
  obtain ⟨T,count,word⟩:=Donor.prepare jp fp ((mul_le_mul_of_nonneg_right q8 f0.le).trans raw.le) room fit ds
  have pre:h/z^4840=q^8:=(eq_div_iff f0.ne').mpr raw |>.symm
  rw [pre] at word
  have c1:1≤donor z C:=by nlinarith only [lo,X.floor,X.large,sq_nonneg (z-1)]
  have wp:1≤W (q^8) (donor z C):=Nat.one_le_cast.mpr (Balance.one (one_le_pow₀ q1) c1)
  have size:(T:ℝ)≤W (q^8) (donor z C):=Nat.cast_le.mpr (maximum (pow_pos (zero_lt_one.trans_le q1) 8) T word)
  have paid:(T:ℝ)+1≤2*(8*(z^8)^3*B.trace.length):=by linarith only [size,wp,run]
  have cp:0<C:=(sq_pos_of_pos zp).trans_le X.floor
  generalize hd : rounds = d at count ⊢
  have s:0≤(4:ℝ)^d*(2*((2:ℝ)^d*(262144*C*z^4840))):=by positivity
  have cap:=mul_le_mul_of_nonneg_right X.top (show 0≤((4:ℝ)^d*2*(2:ℝ)^d*262144*2*8)*z^4864*(B.trace.length:ℝ) by positivity)
  refine ⟨B,price,count.trans ((mul_le_mul_of_nonneg_left paid s).trans ?_)⟩
  rw [←coefficient]
  convert cap using 1 <;> ring
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
