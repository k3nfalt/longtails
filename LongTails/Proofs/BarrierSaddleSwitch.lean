import LongTails.Proofs.RelativeHessianGate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace LongTails.Proofs.BarrierSaddleSwitch

open RelativeHessianGate

noncomputable section

def ramp (a t : ℝ) := gate ((t - a) / 5 + 1 / 10)
def r₁ (a t : ℝ) := gateSlope ((t - a) / 5 + 1 / 10) / 5
def r₂ (a t : ℝ) := gateCurvature ((t - a) / 5 + 1 / 10) / 25
def r₃ (a t : ℝ) := gateThird ((t - a) / 5 + 1 / 10) / 125

lemma dr (a t : ℝ) : HasDerivAt (ramp a) (r₁ a t) t := by
  convert (gate_hasDerivAt _).comp t ((((hasDerivAt_id' t).sub_const a).div_const 5).add_const
    (1 / 10)) using 1
  · rfl
  unfold r₁
  ring

lemma dr₁ (a t : ℝ) : HasDerivAt (r₁ a) (r₂ a t) t := by
  convert ((gateSlope_hasDerivAt _).comp t ((((hasDerivAt_id' t).sub_const a).div_const 5).add_const
    (1 / 10))).div_const 5 using 1
  · rfl
  unfold r₂
  ring

lemma dr₂ (a t : ℝ) : HasDerivAt (r₂ a) (r₃ a t) t := by
  convert ((gateCurvature_hasDerivAt _).comp t ((((hasDerivAt_id' t).sub_const a).div_const 5).add_const
    (1 / 10))).div_const 25 using 1
  · rfl
  unfold r₃
  ring

lemma flat {a t : ℝ} (h : t ≤ a) :
    ramp a t = 0 ∧ r₁ a t = 0 ∧ r₂ a t = 0 ∧ r₃ a t = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := gate_flat (show (t - a) / 5 + 1 / 10 ≤ 1 / 10 by linarith)
  simp only [ramp, r₁, r₂, r₃, h₀, h₁, h₂, h₃, zero_div, and_self]

lemma full {a t : ℝ} (h : a + 1 / 2 ≤ t) :
    ramp a t = 1 ∧ r₁ a t = 0 ∧ r₂ a t = 0 ∧ r₃ a t = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := gate_saturated (show 1 / 5 ≤ (t - a) / 5 + 1 / 10 by linarith)
  simp only [ramp, r₁, r₂, r₃, h₀, h₁, h₂, h₃, zero_div, and_self]

lemma range (a t : ℝ) : 0 ≤ ramp a t ∧ ramp a t ≤ 1 := gate_bounds _

lemma jets (a t : ℝ) :
    0 ≤ r₁ a t ∧ r₁ a t ≤ 2 ^ 24 ∧ |r₂ a t| ≤ 2 ^ 24 ∧ |r₃ a t| ≤ 2 ^ 24 := by
  obtain ⟨h₁, h₂, h₃⟩ := gate_jet_bounds ((t - a) / 5 + 1 / 10)
  have hn := gateSlope_nonneg ((t - a) / 5 + 1 / 10)
  rw [abs_of_nonneg hn] at h₁
  simp only [r₁, r₂, r₃, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25),
    abs_of_pos (by norm_num : (0 : ℝ) < 125)]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

lemma convex_half {a t : ℝ} (h : t ≤ a + 1 / 4) : 0 ≤ r₂ a t := by
  by_cases h₀ : t ≤ a
  · rw [(flat h₀).2.2.1]
  let u := 40 * ((t - a) / 5 + 1 / 10) - 4
  have hu : 0 ≤ u := by unfold u; linarith
  have h₂ : u ≤ 2 := by unfold u; linarith
  have hh : 0 ≤ spline 2 u := by
    simp only [spline, positivePower, max_eq_left hu, max_eq_right (show u - 2 ≤ 0 by linarith),
      max_eq_right (show u - 3 ≤ 0 by linarith), max_eq_right (show u - 4 ≤ 0 by linarith)]
    rcases le_total (u - 1) 0 with hl | hl
    · rw [max_eq_right hl]; nlinarith
    · rw [max_eq_left hl]; nlinarith [mul_nonneg (show 0 ≤ 2 - u by linarith) hu]
  exact div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 800) hh) (by norm_num)

lemma half {a t : ℝ} (h : a + 1 / 4 ≤ t) : 1 / 2 ≤ ramp a t := by
  have hmid : gate (3 / 20) = 1 / 2 := by norm_num [gate, spline, positivePower, max_def]
  rw [← hmid]
  exact gate_monotone (by linarith : 3 / 20 ≤ (t - a) / 5 + 1 / 10)

def A (t : ℝ) := ramp (9 / 4) t + ramp (9 / 4) (-t)
def A₁ (t : ℝ) := r₁ (9 / 4) t - r₁ (9 / 4) (-t)
def A₂ (t : ℝ) := r₂ (9 / 4) t + r₂ (9 / 4) (-t)
def A₃ (t : ℝ) := r₃ (9 / 4) t - r₃ (9 / 4) (-t)

lemma dA (t : ℝ) : HasDerivAt A (A₁ t) t := by
  convert (dr (9 / 4) t).add ((dr (9 / 4) (-t)).comp t (hasDerivAt_id' t).neg) using 1
  · rfl
  unfold A₁
  ring

lemma dA₁ (t : ℝ) : HasDerivAt A₁ (A₂ t) t := by
  convert (dr₁ (9 / 4) t).sub ((dr₁ (9 / 4) (-t)).comp t (hasDerivAt_id' t).neg) using 1
  · rfl
  unfold A₂
  ring

lemma dA₂ (t : ℝ) : HasDerivAt A₂ (A₃ t) t := by
  convert (dr₂ (9 / 4) t).add ((dr₂ (9 / 4) (-t)).comp t (hasDerivAt_id' t).neg) using 1
  · rfl
  unfold A₃
  ring

lemma smooth_A : ContDiff ℝ 3 A := by
  have h := gate_contDiff
  unfold A ramp
  fun_prop

lemma A_bounds (t : ℝ) : 0 ≤ A t ∧ A t ≤ 1 := by
  unfold A
  rcases le_total t 0 with h | h
  · rw [(flat (show t ≤ 9 / 4 by linarith)).1, zero_add]
    exact range _ _
  · rw [(flat (show -t ≤ 9 / 4 by linarith)).1, add_zero]
    exact range _ _

lemma A_half {t : ℝ} (ht : 5 / 2 ≤ |t|) : 1 / 2 ≤ A t := by
  unfold A
  rcases le_abs.mp ht with h | h
  · exact le_add_of_le_of_nonneg (half (by linarith)) (range _ _).1
  · exact le_add_of_nonneg_of_le (range _ _).1 (half (by linarith))

lemma A_convex {t : ℝ} (ht : |t| ≤ 5 / 2) : 0 ≤ A₂ t := by
  obtain ⟨h, h'⟩ := abs_le.mp ht
  exact add_nonneg (convex_half (by linarith)) (convex_half (by linarith))

lemma A_flat {t : ℝ} (ht : |t| ≤ 9 / 4) : A t = 0 ∧ A₁ t = 0 ∧ A₂ t = 0 ∧ A₃ t = 0 := by
  obtain ⟨h, h'⟩ := abs_le.mp ht
  obtain ⟨a,b,c,d⟩ := flat h'
  obtain ⟨e,f,g,i⟩ := flat (show -t ≤ 9 / 4 by linarith)
  simp [A, A₁, A₂, A₃, a,b,c,d,e,f,g,i]

lemma A_full {t : ℝ} (ht : 11 / 4 ≤ |t|) : A t = 1 ∧ A₁ t = 0 ∧ A₂ t = 0 ∧ A₃ t = 0 := by
  rcases le_abs.mp ht with h | h
  · obtain ⟨a,b,c,d⟩ := full (show 9 / 4 + 1 / 2 ≤ t by linarith)
    obtain ⟨e,f,g,i⟩ := flat (show -t ≤ 9 / 4 by linarith)
    simp [A, A₁, A₂, A₃, a,b,c,d,e,f,g,i]
  · obtain ⟨a,b,c,d⟩ := full (show 9 / 4 + 1 / 2 ≤ -t by linarith)
    obtain ⟨e,f,g,i⟩ := flat (show t ≤ 9 / 4 by linarith)
    simp [A, A₁, A₂, A₃, a,b,c,d,e,f,g,i]

end
end LongTails.Proofs.BarrierSaddleSwitch
