import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeSupply
import LongTails.Proofs.SeparableLogisticIsotonic.Donor
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource CalendarSource.PriceTree CalendarPrice CutTree
variable {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d)
local notation "sN" => (2^d:ℕ)
local notation "A" => (10^d:ℕ)
local notation "J" => levels Z
local notation "g" => roundsUsed Z C d
local notation "K" => (Z^8)
local notation "h" => scale (Real.exp Z) C ε
local notation "q" => pitch h Z d
local notation "v" => sourcePrice Z C d
local notation "V" => width K q 0
local notation "F" => (Z^(200*A))
attribute [local instance] Realization.ft Realization.di Realization.ng Realization.ip Realization.fd

include X in
lemma durationFor {P:ℝ} (k:ℕ) (small:(k:ℝ)≤Z/100)
    (found:∃B:Realization V (V^sN) ((Z^32)^A) (1-4/Z^7+d/(Z^8)),
      W (width K q d) (C-(k:ℝ)*(C/(256*J)))≤(2*K)^(sN-1:ℕ)*(B.trace.length:ℝ) ∧ 16+‖B.trace.axis‖^2≤P):
    ∃B:Realization V (V^sN) ((Z^32)^A) (1-4/Z^7+d/(Z^8)),
      2*W (131072*h) C≤2^(3*k+sN+20)*C*Z^(200*A+8*(sN-1))*(B.trace.length:ℝ) ∧ 16+‖B.trace.axis‖^2≤P:=by
  obtain ⟨B,run,price⟩:=found
  obtain ⟨low,_,_,_,_,cf,_,virt⟩:=basic X
  have Z1:1≤Z:=by linarith only [low]
  have Zp:=zero_lt_one.trans_le Z1
  have cp:0<C:=by linarith only [cf,low]
  obtain ⟨q1,_,_,_,_,raw,_⟩:=scaleFacts X
  have space:=(reserve X).2.2.2.2
  obtain ⟨_,_,_,_,_,fit,_⟩:=CalendarNumbers.roots virt
  have bounds:=index Z1
  have jp:0<J:=Nat.cast_pos.mp (by linarith only [bounds.1,low]:(0:ℝ)<J)
  have f1:1≤F:=one_le_pow₀ Z1
  have fp:=zero_lt_one.trans_le f1
  have k1:1≤K:=one_le_pow₀ Z1
  have t2:2≤width K q d:=by
    have high:2≤K*span q d:=by
      have cheap:Z≤K:=by simpa using pow_le_pow_right₀ Z1 (by decide:1≤8)
      exact (show 2≤K by linarith only [low,cheap]).trans (le_mul_of_one_le_right (zero_le_one.trans k1) (one_le_pow₀ q1))
    exact high.trans (by dsimp only [width];simpa using pow_le_pow_right₀ (show 1≤K*span q d by linarith only [high]) (by decide:1≤4))
  obtain ⟨T,count,word⟩:=Donor.prepare jp f1 ((mul_le_mul_of_nonneg_left t2 fp.le).trans_eq' (by ring) |>.trans_eq raw)
    space (fit k small) (by linarith only [small,bounds.1,low])
  have div:h/F=width K q d:=(div_eq_iff fp.ne').mpr (by linarith only [raw,mul_comm F (width K q d)])
  rw [div] at word
  have t:(T:ℝ)≤W (width K q d) (C-(k:ℝ)*(C/(256*J))):=Nat.cast_le.mpr (maximum (by linarith only [t2]:0<width K q d) T word)
  have bp:0≤(B.trace.length:ℝ):=Nat.cast_nonneg _
  have fast:1≤(2*K)^(sN-1:ℕ):=one_le_pow₀ (by linarith only [k1])
  have scaled:1≤(2*K)^(sN-1:ℕ)*(B.trace.length:ℝ):=one_le_mul_of_one_le_of_one_le fast (by exact_mod_cast B.trace.nonempty)
  have length:(T:ℝ)+1≤2*((2*K)^(sN-1:ℕ)*(B.trace.length:ℝ)):=by linarith only [t,run,scaled]
  have use:=count.trans (mul_le_mul_of_nonneg_left length (show 0≤(4:ℝ)^k*(2*((2:ℝ)^k*(262144*C*F))) by positivity))
  have ax:1≤sN:=Nat.one_le_pow _ _ (by decide)
  have coeff:(4:ℝ)^k*2^k*2^(sN-1:ℕ)*2097152=2^(3*k+sN+20):=by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,show (2097152:ℝ)=2^21 by norm_num,←pow_add,←pow_add,←pow_add]
    congr 1;omega
  refine ⟨B,?_,price⟩
  change 2*(envelope (131072*h) C:ℝ)≤_
  rw [←coeff,pow_add,pow_mul Z 8 (sN-1)]
  rw [mul_pow] at use
  nlinarith only [use]

include X in
lemma duration :
    ∃B:Realization V (V^sN) ((Z^32)^A) (1-4/Z^7+d/(Z^8)),
      2*W (131072*h) C≤2^(3*g+sN+20)*C*Z^(200*A+8*(sN-1))*(B.trace.length:ℝ) ∧ 16+‖B.trace.axis‖^2≤C:=by
  exact durationFor X g (reserve X).2.2.2.1 (bank X)

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
