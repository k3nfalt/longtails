import LongTails.Proofs.PowerMarginPanelPrice
import LongTails.Proofs.PowerMarginPanelLittle
import LongTails.Proofs.PowerMarginPanelMixture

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

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma hard (heigh : (8:ℝ)*k ≤ exp C.L) (hl : C.Limit k p.d n) (hd : C.δ = 1024*C.L^2*noise p a)
    (ht : 8*(n:ℝ) ≤ exp (p.β*C.L)) (hs : 2^20*C.L*√k ≤ C.σ^2*√p.d)
    (he : 2^20*p.ε*√k ≤ a*C.σ^2) : Hard p H.transfer n := by
  intro α hα T w hw hw'
  by_contra h
  push Not at h
  have lo := H.total_score C T w hw hw' hl hd ht
  have hi (j : α) (_ : j ∈ univ) := (H.score_int C (k:=k) (T j)).const_mul (w j)
  obtain ⟨hg,hu⟩ := total_int (k:=k) (NeZero.pos p.d) C.one heigh
  have hh := integral_mono (integrable_finsetSum _ hi)
    ((hg.const_mul (24*k:ℝ)).add (integrable_const
      (8*k*length k p.d/amp p a*(2*p.ε)))) (fun G => H.at_most C T w hw hw' G h)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hg.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  have ha : 0 < a := by linarith [H.lower,H.valid.2.2.2.2.2.2]
  exact (not_le.mpr (little C hs he ha)) ((lo.trans hh).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _))

end Beam

end LongTails.Proofs.PowerMarginPanel
