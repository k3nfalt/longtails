import LongTails.Proofs.BarrierSaddleSwitch

namespace LongTails.Proofs.BarrierSaddleProfiles

open BarrierSaddleSwitch

noncomputable section

def b (t : ℝ) := -2 * (t - 1) * ramp 1 t + 2 * (t - 3) * ramp 3 t + 4 * ramp 5 t
def b₁ (t : ℝ) := -2 * (ramp 1 t + (t - 1) * r₁ 1 t) +
  2 * (ramp 3 t + (t - 3) * r₁ 3 t) + 4 * r₁ 5 t
def b₂ (t : ℝ) := -2 * (2 * r₁ 1 t + (t - 1) * r₂ 1 t) +
  2 * (2 * r₁ 3 t + (t - 3) * r₂ 3 t) + 4 * r₂ 5 t

def B₁ (t : ℝ) := b t - b (-t)
def B₂ (t : ℝ) := b₁ t + b₁ (-t)
def B₃ (t : ℝ) := b₂ t - b₂ (-t)
def B (t : ℝ) := ∫ u in (0 : ℝ)..t, B₁ u

def P₁ (t : ℝ) := 4 * t * (1 - ramp 3 t - ramp 3 (-t))
def P₂ (t : ℝ) := 4 * (1 - ramp 3 t - ramp 3 (-t)) + 4 * t * (r₁ 3 (-t) - r₁ 3 t)
def P₃ (t : ℝ) := 8 * (r₁ 3 (-t) - r₁ 3 t) - 4 * t * (r₂ 3 (-t) + r₂ 3 t)
def P (t : ℝ) := 256 + ∫ u in (0 : ℝ)..t, P₁ u

lemma db (t : ℝ) : HasDerivAt b (b₁ t) t := by
  have h (a : ℝ) := ((hasDerivAt_id' t).sub_const a).mul (dr a t)
  convert (((h 1).const_mul (-2)).add ((h 3).const_mul 2)).add ((dr 5 t).const_mul 4) using 1
  · funext u
    simp only [b, Pi.add_apply, Pi.mul_apply]
    ring
  · unfold b₁
    ring

lemma db₁ (t : ℝ) : HasDerivAt b₁ (b₂ t) t := by
  have h (a : ℝ) := (dr a t).add (((hasDerivAt_id' t).sub_const a).mul (dr₁ a t))
  convert (((h 1).const_mul (-2)).add ((h 3).const_mul 2)).add ((dr₁ 5 t).const_mul 4) using 1
  · rfl
  · unfold b₂
    ring

lemma dB₁ (t : ℝ) : HasDerivAt B₁ (B₂ t) t := by
  convert (db t).sub ((db (-t)).comp t (hasDerivAt_id' t).neg) using 1
  · rfl
  · unfold B₂
    ring

lemma dB₂ (t : ℝ) : HasDerivAt B₂ (B₃ t) t := by
  convert (db₁ t).add ((db₁ (-t)).comp t (hasDerivAt_id' t).neg) using 1
  · rfl
  · unfold B₃
    ring

lemma dP₁ (t : ℝ) : HasDerivAt P₁ (P₂ t) t := by
  have h := ((dr 3 t).const_sub 1).sub ((dr 3 (-t)).comp t (hasDerivAt_id' t).neg)
  convert ((hasDerivAt_id' t).const_mul 4).mul h using 1
  · rfl
  · simp only [P₂, Pi.sub_apply, Function.comp_apply]
    ring

lemma dP₂ (t : ℝ) : HasDerivAt P₂ (P₃ t) t := by
  have h := ((dr 3 t).const_sub 1).sub ((dr 3 (-t)).comp t (hasDerivAt_id' t).neg)
  have h' := ((dr₁ 3 (-t)).comp t (hasDerivAt_id' t).neg).sub (dr₁ 3 t)
  convert (h.const_mul 4).add (((hasDerivAt_id' t).const_mul 4).mul h') using 1
  · rfl
  · simp only [P₃, Pi.sub_apply, Function.comp_apply]
    ring

lemma primitive_deriv {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (t : ℝ) :
    HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, f u) (f t) t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma dB (t : ℝ) : HasDerivAt B (B₁ t) t := primitive_deriv dB₁ t

lemma dP (t : ℝ) : HasDerivAt P (P₁ t) t := (primitive_deriv dP₁ t).const_add 256

lemma smooth_B : ContDiff ℝ 3 B := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num]
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun x => (dB x).differentiableAt, by simp, ?_⟩
  rw [show deriv B = B₁ from funext fun x => (dB x).deriv]
  have h := RelativeHessianGate.gate_contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  unfold B₁ b ramp
  fun_prop

lemma smooth_P : ContDiff ℝ 3 P := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num]
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun x => (dP x).differentiableAt, by simp, ?_⟩
  rw [show deriv P = P₁ from funext fun x => (dP x).deriv]
  have h := RelativeHessianGate.gate_contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  unfold P₁ ramp
  fun_prop

lemma b_flat {t : ℝ} (h : t ≤ 1) : b t = 0 ∧ b₁ t = 0 ∧ b₂ t = 0 := by
  obtain ⟨a,c,d,_⟩ := flat h
  obtain ⟨e,f,g,_⟩ := flat (show t ≤ 3 by linarith)
  obtain ⟨i,j,k,_⟩ := flat (show t ≤ 5 by linarith)
  simp [b,b₁,b₂,a,c,d,e,f,g,i,j,k]

lemma b_full {t : ℝ} (h : 11 / 2 ≤ t) : b t = 0 ∧ b₁ t = 0 ∧ b₂ t = 0 := by
  obtain ⟨a,c,d,_⟩ := full (show 1 + 1 / 2 ≤ t by linarith)
  obtain ⟨e,f,g,_⟩ := full (show 3 + 1 / 2 ≤ t by linarith)
  obtain ⟨i,j,k,_⟩ := full (show 5 + 1 / 2 ≤ t by linarith)
  norm_num [b,b₁,b₂,a,c,d,e,f,g,i,j,k]
  ring

lemma nonneg_form {t : ℝ} (h : 0 ≤ t) :
    B₁ t = b t ∧ B₂ t = b₁ t ∧ B₃ t = b₂ t ∧
    P₁ t = 4 * t * (1 - ramp 3 t) ∧
    P₂ t = 4 * (1 - ramp 3 t) - 4 * t * r₁ 3 t ∧
    P₃ t = -8 * r₁ 3 t - 4 * t * r₂ 3 t := by
  obtain ⟨a,c,d⟩ := b_flat (show -t ≤ 1 by linarith)
  obtain ⟨e,f,g,_⟩ := flat (show -t ≤ 3 by linarith)
  simp only [B₁,B₂,B₃,P₁,P₂,P₃,a,c,d,e,f,g]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

lemma parity (t : ℝ) : B₁ (-t) = -B₁ t ∧ B₂ (-t) = B₂ t ∧ B₃ (-t) = -B₃ t ∧
    P₁ (-t) = -P₁ t ∧ P₂ (-t) = P₂ t ∧ P₃ (-t) = -P₃ t ∧ A₁ (-t) = -A₁ t := by
  simp only [B₁,B₂,B₃,P₁,P₂,P₃,A₁,neg_neg]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end
end LongTails.Proofs.BarrierSaddleProfiles
