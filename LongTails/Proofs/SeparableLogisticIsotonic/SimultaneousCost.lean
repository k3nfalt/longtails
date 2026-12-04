import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace LogisticRenewal.Simultaneous
lemma total_cost {z C y : ℝ} {J d : ℕ} (z1 : 1 ≤ z) (y1 : 1 ≤ y)
    (cp : 0 ≤ C) (price : C ≤ 2*y) (ju : (J:ℝ) ≤ 5*z) :
    let F := (2:ℝ)^112*(y^3/z)
    8*((4:ℝ)^d*(2*(2^d*(262144*C*F))))*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2
      ≤ 2^(3*d+143)*(y^5*z) := by
  intro F
  have zp := zero_lt_one.trans_le z1
  have ceilC : (⌈C⌉₊:ℝ)+1 ≤ 4*y := by linarith only [Nat.ceil_lt_add_one cp,price,y1]
  have levels : (J:ℝ)+2 ≤ 7*z := by linarith only [ju,z1]
  have fn : 0 ≤ F := by dsimp [F]; positivity
  have qty : 0 ≤ y^5*z := by positivity
  calc
    _ ≤ 8*((4:ℝ)^d*(2*(2^d*(262144*(2*y)*F))))*(4*y)*(7*z)^2 := by gcongr
    _ = (2:ℝ)^(3*d)*(8*2*262144*2*2^112*4*49)*(y^5*z) := by
      rw [show (4:ℝ)^d=(2:ℝ)^(2*d) by rw [pow_mul];congr 1;norm_num,
        show 3*d=2*d+d by omega,pow_add]
      dsimp only [F]
      field_simp
      ring
    _ ≤ _ := by rw [pow_add]; gcongr; norm_num

end LogisticRenewal.Simultaneous
