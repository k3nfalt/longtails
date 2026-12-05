import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticRepeatTuning

lemma bounds {a V : ℝ} {d m : ℕ} (hd : 0<d) (ha : 0<a) (ha' : a<1)
    (hV : 0<V) (hm : (m:ℝ)+1≤min (V^(1/(d:ℝ))/2)
      (Real.log V/(2*d*Real.log (1/a)))) :
    1≤V ∧ (2*(m:ℝ))^d≤V ∧ 1≤a^((2*m+1)*d)*V := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hlog := Real.log_pos ((lt_div_iff₀ ha).mpr (by linarith) : 1<1/a)
  have hm' := (le_min_iff.mp hm).2
  rw [le_div_iff₀ (by positivity)] at hm'
  have hlogV : 0≤Real.log V := (by positivity : 0 ≤ ((m:ℝ)+1)*(2*d*Real.log (1/a))).trans hm'
  have hmass : 2*(m:ℝ) ≤ V^(1/(d:ℝ)) := by linarith [(le_min_iff.mp hm).1]
  refine ⟨(Real.log_nonneg_iff hV).mp hlogV,?_,?_⟩
  · calc
      _ ≤ (V^(1/(d:ℝ)))^d := pow_le_pow_left₀ (by positivity) hmass _
      _ = V := by rw [← Real.rpow_natCast,← Real.rpow_mul hV.le,one_div_mul_cancel hd'.ne',Real.rpow_one]
  · apply (Real.log_le_log_iff zero_lt_one (mul_pos (pow_pos ha _) hV)).mp
    rw [Real.log_one,Real.log_mul (pow_pos ha _).ne' hV.ne',Real.log_pow]
    push_cast
    rw [one_div,Real.log_inv] at hm' hlog
    nlinarith only [hm',mul_nonneg hd'.le hlog.le]

lemma normalized {n ε : ℝ} (hn : 0<n) (he : 0<ε) :
    let Q := (1/(2*n*ε))^(1/100:ℝ)
    0<Q ∧ n*ε*Q^100<1 := by
  let w := 2*n*ε
  have hw : 0<w := by dsimp [w]; positivity
  have hp : (0:ℝ)<1/w := one_div_pos.mpr hw
  refine ⟨Real.rpow_pos_of_pos hp _,?_⟩
  change n*ε*((1/w)^(1/100:ℝ))^100<1
  rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
  norm_num
  dsimp only [w]
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  nlinarith only [mul_pos hn he]

end LongTails.Proofs.SeparableLogisticRepeatTuning
