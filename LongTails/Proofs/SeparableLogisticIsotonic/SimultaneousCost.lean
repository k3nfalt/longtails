import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace LogisticRenewal.Simultaneous
lemma total_cost {z C:ℝ} {J d:ℕ} (z1:1≤z) (cp:0≤C) (cap:C≤2*z^2) (ju:(J:ℝ)≤5*z):
    8*((4:ℝ)^d*(2*(2^d*(262144*C*(2^112*z^5)))))*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2
      ≤2^(3*d+143)*z^11:=by
  have zn:=zero_le_one.trans z1
  have z2:1≤z^2:=one_le_pow₀ z1
  have ceilC:(⌈C⌉₊:ℝ)+1≤4*z^2:=by linarith only [Nat.ceil_lt_add_one cp,cap,z2]
  have level:(J:ℝ)+2≤7*z:=by linarith only [ju,z1]
  calc
    _ ≤ 8*((4:ℝ)^d*(2*(2^d*(262144*(2*z^2)*(2^112*z^5)))))*(4*z^2)*(7*z)^2:=by gcongr
    _ = (2:ℝ)^(3*d)*(8*2*262144*2*2^112*4*49)*z^11:=by
      rw [show (4:ℝ)^d=(2:ℝ)^(2*d) by rw [pow_mul];congr 1;norm_num,show 3*d=2*d+d by omega,pow_add];ring
    _ ≤ _:=by rw [pow_add];gcongr;norm_num
end LogisticRenewal.Simultaneous
