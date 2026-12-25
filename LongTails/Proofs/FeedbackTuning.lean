import LongTails.Proofs.FeedbackEnergy
import LongTails.Proofs.FeedbackGeometry

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

namespace Trial

variable {p : Params} (a : Trial p)

lemma calibrate (hp : valid p) (hn : 0 < a.c.N)
    (hm : a.c.m = 1 + ⌊16 * p.D * a.c.N * Real.sqrt a.c.N / (p.L*p.R)⌋₊)
    (hs : a.c.s = p.L*p.R / (16 * Real.sqrt ((a.c.N : ℝ) * (p.d + 1 : ℝ))))
    (he : ∀ i xs, energy (a.r i) xs ≤ (xs.length : ℝ) * p.D^2) :
    a.Calibrated := by
  have hL := hp.1
  have hR := hp.2.1
  have hD := hp.2.2.1
  refine ⟨hp,hn,by rw [hm]; omega,by rw [hs]; positivity,?_,?_,he⟩
  · have hl : 16 * p.D * a.c.N * Real.sqrt a.c.N / (p.L*p.R) < a.c.m := by
      rw [hm,Nat.add_comm,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have ht := (div_lt_iff₀ (by positivity : 0 < p.L*p.R)).mp hl
    have h := pow_le_pow_left₀ (by positivity) ht.le 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at h
    linarith only [h]
  · rw [hs,div_pow,mul_pow (16:ℝ), Real.sq_sqrt (by positivity)]
    field_simp
    ring

variable {f : Point p → ℝ} {u : Point p}

lemma skip (H : a.Geometry f u) (hL : 0 < p.L) (hr : p.L*p.R^2 ≤ 2*p.ε) :
    f (a.mom 0).x - f u ≤ p.ε := by
  have hu : a.G u = 0 := by
    rw [← (H.grad u).gradient]
    simp [gradient,(H.best.isLocalMin Filter.univ_mem).fderiv_eq_zero]
  have h := OracleTemplate.Gradient.smooth_upper_bound H.grad H.lip u 0
  simp only [hu,inner_zero_left,zero_sub,norm_neg] at h
  change f 0 - f u ≤ _
  linarith only [hr,h,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) H.radius 2) hL.le]

lemma accuracy (h : a.Calibrated)
    (hn : 8 * Real.sqrt (p.L*p.R^2/p.ε) ≤ (a.c.N : ℝ))
    (he : p.L * (a.c.N : ℝ)^2 * (f (a.mom a.c.N).x - f u) ≤ 20 * (p.L*p.R)^2) :
    f (a.mom a.c.N).x - f u ≤ p.ε := by
  have hL := h.valid.1
  have hε := h.valid.2.2.2.1
  have hN := h.hn
  have hR := h.valid.2.1
  have hw := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc] at hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < p.L * (a.c.N : ℝ)^2)
  linarith only [he, mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hw) hL.le, sq_nonneg (p.L*p.R)]

end Trial

end

end LongTails.Proofs.TimedFeedback
