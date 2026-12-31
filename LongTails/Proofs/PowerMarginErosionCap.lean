import LongTails.Proofs.PowerMarginErosionHits

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

def Ceiling (α z r b c : ℝ) : Prop :=
  c ≤ b + 4*α*r ∧ (0 < r → c ≤ b + r*(4*α*(1-log r)-z))

variable {α z r t b c : ℝ}

lemma Ceiling.start (hα : 0 ≤ α) (hr : r ≤ 1) :
    Ceiling α 0 r b (b+4*α*r) := by
  refine ⟨le_rfl,fun h => ?_⟩
  have he := Real.log_nonpos h.le hr
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα h.le) he]

lemma Ceiling.move (hc : Ceiling α z r b c) {h : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) :
    Ceiling α (z+h) r b (c-h*r) := by
  refine ⟨(sub_le_self c (mul_nonneg hh hr)).trans hc.1,fun h' => ?_⟩
  linarith only [hc.2 h']

lemma Ceiling.earlier (hc : Ceiling α z r b c) {w : ℝ} (hz : w ≤ z) :
    Ceiling α w r b c := by
  refine ⟨hc.1,fun hr => ?_⟩
  linarith only [hc.2 hr,mul_le_mul_of_nonneg_left hz hr.le]

lemma Ceiling.cap (hc : Ceiling α z r b c) (hα : 0 ≤ α) (ht : t ≤ r) (d : ℝ) :
    Ceiling α z t (b-d) (min (c-d) (b-d+4*α*t)) := by
  refine ⟨min_le_right _ _,fun ht' => ?_⟩
  by_cases ha : 4*α ≤ 4*α*(1-log t)-z
  · exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left ha ht'.le])
  have hr := ht'.trans_le ht
  have he := Real.log_le_sub_one_of_pos (div_pos ht' hr)
  rw [Real.log_div ht'.ne' hr.ne'] at he
  have h := mul_le_mul_of_nonneg_left he hr.le
  rw [mul_sub r (t/r),mul_div_cancel₀ _ hr.ne'] at h
  refine (min_le_left _ _).trans ?_
  linarith only [hc.2 hr,mul_le_mul_of_nonneg_left h hα,
    mul_le_mul_of_nonneg_left (not_le.mp ha).le (sub_nonneg.mpr ht)]

lemma Ceiling.finish (hc : Ceiling α z r b c) (hα : 0 < α)
    {L : ℝ} (hz : 4*α*(L+5) ≤ z) (hr : exp (-(L+2)) ≤ r) :
    c < b-4*α*r := by
  have hp := (exp_pos _).trans_le hr
  have hl := (le_log_iff_exp_le hp).mpr hr
  have hm : 4*α*(1-log r)-z < -4*α := by
    linarith only [mul_le_mul_of_nonneg_left hl hα.le,hz,hα]
  linarith only [hc.2 hp,mul_lt_mul_of_pos_left hm hp]

end LongTails.Proofs.PowerMarginErosion
