import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPairGrowth

lemma block {δ μ τ S S' M F c₃ : ℝ} (hδ : 0 ≤ δ) (δu : δ ≤ 2) (hμ : 0 ≤ μ)
    (reserve : τ ≤ μ/64) (hf : 0 ≤ F) (leak : 64*F ≤ δ*μ)
    (angle : -2 ≤ c₃) (mass : μ ≤ M) (both : S ≤ 2*τ+2*M)
    (motion : S'=S+δ*(M-F)+c₃*F) :
    (1+δ/4)*(S+μ) ≤ S'+μ := by
  have dep := mul_le_mul_of_nonneg_right δu hf
  have off := mul_le_mul_of_nonneg_right angle hf
  have b := mul_le_mul_of_nonneg_left both hδ
  have m := mul_le_mul_of_nonneg_left mass hδ
  have t := mul_le_mul_of_nonneg_left reserve hδ
  nlinarith only [motion,dep,off,b,m,t,leak,mul_nonneg hδ hμ]

lemma run_length {δ μ U : ℝ} (hδ : 0 < δ) (δu : δ ≤ 2) (hm : 0 < μ)
    (S : ℕ → ℝ) {t : ℕ} (start : 0 ≤ S 0) (cap : S t ≤ U)
    (grow : ∀ j<t, (1+δ/4)*(S j+μ) ≤ S (j+1)+μ) :
    δ*t ≤ 8*Real.log (1+U/μ) := by
  have pos : 0 < 1+δ/4 := by linarith
  have growth (j : ℕ) (hj : j ≤ t) : (1+δ/4)^j*μ ≤ S j+μ := by
    induction j with
    | zero => simpa only [pow_zero,one_mul,le_add_iff_nonneg_left] using start
    | succ j ih =>
      have st := grow j (by omega)
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) pos.le).trans st
  have ub : (1+δ/4)^t ≤ 1+U/μ := by
    have eq : (1+U/μ)*μ = μ+U := by field_simp
    apply (mul_le_mul_iff_left₀ hm).mp
    rw [eq]
    linarith only [growth t le_rfl,cap]
  have l := Real.log_le_log (pow_pos pos t) ub
  rw [Real.log_pow] at l
  have bnd := Real.one_sub_inv_le_log_of_pos pos
  have mul := mul_le_mul_of_nonneg_right (show δ/8 ≤ 1-(1+δ/4)⁻¹ by
      rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ pos]
      nlinarith only [mul_nonneg hδ.le (by linarith only [δu] : 0 ≤ 4-δ)]) (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  nlinarith only [l,mul,mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma complete_charge {δ W μ V U M : ℝ} {t : ℕ} (hδ : 0 < δ) (mass : V ≤ 4*δ*W*M)
    (initial : 1/2 ≤ V) (length : δ*t ≤ 8*Real.log (1+U/μ))
    (logpos : 0 ≤ Real.log (1+U/μ)) :
    (t:ℝ) ≤ 64*W*M*Real.log (1+U/μ) := by
  apply le_of_mul_le_mul_left (a := δ)
  · nlinarith only [mul_le_mul_of_nonneg_right (initial.trans mass) logpos,length]
  · exact hδ

end LongTails.Proofs.SeparableLogisticPairGrowth
