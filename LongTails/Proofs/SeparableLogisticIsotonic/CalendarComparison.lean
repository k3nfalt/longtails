import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPurchase
import LongTails.Proofs.SeparableLogisticIsotonic.VariableReserve
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section

lemma polynomial {z C:ℝ} (large:1000000000000≤z) (cp:0<C)
    (price:z^2≤C*Real.log z*(1+Real.log (Real.log z))):
    (2:ℝ)^(3*passes z C+24)≤z^64000000:=by
  let k:=VariableReserve.rounds z C
  let w:=RadixReserve.width z C
  have zp:0<z:=by linarith only [large]
  have wp:0<w:=zero_lt_one.trans_le (RadixReserve.positive z C)
  have src:spare z C≤1024*z/w:=min_le_left ..
  have d:262144*(z^2/(2*C*w))≤(k:ℝ):=by
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num:(0:ℝ)≤262144)).trans (Nat.le_ceil _)
  have val:2048*z*spare z C/C≤16*k:=by
    apply (div_le_iff₀ cp).mpr
    have a:=mul_le_mul_of_nonneg_left src (show 0≤2048*z by positivity)
    have b:=mul_le_mul_of_nonneg_right d cp.le
    have eq:2048*z*(1024*z/w)=16*(262144*(z^2/(2*C*w))*C):=by field_simp;ring
    linarith only [a,b,eq]
  have paid:passes z C≤16*k:=by apply Nat.ceil_le.mpr;exact_mod_cast val
  have power:3*passes z C+24≤(3*k+143)*16:=by omega
  calc
    _ ≤ (2:ℝ)^((3*k+143)*16):=pow_le_pow_right₀ (by norm_num) power
    _ = ((2:ℝ)^(3*k+143))^16:=pow_mul ..
    _ ≤ (z^4000000)^16:=pow_le_pow_left₀ (by positivity) (VariableReserve.extended large cp price) _
    _ = _:=by rw [←pow_mul]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
