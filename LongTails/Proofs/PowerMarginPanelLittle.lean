import LongTails.Proofs.PowerMarginPanelCut

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

namespace Beam

variable (H : Beam p a)

open PowerMarginExecution PowerMarginPrefix PowerMarginPolicy Gram
open scoped unitInterval

variable [NeZero k] {n : ℕ}

variable (C : Scale)

lemma little (hs : 2^20*C.L*√k ≤ C.σ^2*√p.d)
    (he : 2^20*p.ε*√k ≤ a*C.σ^2) (ha : 0 < a) :
    24*k*(64*C.L*√k*√p.d) + 8*k*length k p.d/amp p a * (2*p.ε) <
      C.σ^2*(k*(p.d:ℝ)/256) := by
  have hd : 0 < (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hv := C.sig.1
  have hu := mul_le_mul_of_nonneg_right hs (show 0 ≤ k*√p.d by positivity)
  have h₁ : 2^20*C.L*√k*(k*√p.d) ≤ C.σ^2*(k*p.d) := by
    refine hu.trans_eq ?_
    rw [show C.σ^2*√p.d*(k*√p.d) = C.σ^2*(k*√p.d^2) by ring,
      sq_sqrt hd.le]
  have h₂ : 8*k*length k p.d/amp p a * (2*p.ε) ≤
      C.σ^2*(k*p.d)/2^16 := by
    have h : 8*k*length k p.d/amp p a * (2*p.ε) = 16*k*p.d*p.ε*√k/a := by
      rw [Gram.length,Real.sqrt_mul hk.le,amp,div_div_eq_mul_div]
      field_simp
      rw [sq_sqrt hd.le]
      ring
    rw [h,div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ k*(p.d:ℝ) by positivity)]
  linarith only [h₁,h₂,show 0 < C.σ^2*k*p.d by positivity]

end Beam

end LongTails.Proofs.PowerMarginPanel
