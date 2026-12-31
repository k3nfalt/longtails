import LongTails.Proofs.PowerMarginPanelCut
import LongTails.Proofs.PowerMarginPanelLines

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
noncomputable def score (D : Tree n p.d) (G : Grid k p.d) :=
  C.σ^2 * C.error (H.watch D k) (fun t => guess k (D.out t).val) G

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma good_score (D : Tree n p.d) (G : Grid k p.d) (hg : deviation G ≤ p.d)
    (u : Ball p.d) (hu : IsMinOn (goal p a G) (Ball p.d) u.val) :
    H.score C D G ≤ 24*k*deviation G + 8*k*length k p.d/amp p a *
      gain D (chance H.transfer (goal p a G)) (loss (goal p a G) u) := by
  rw [←H.exact_reader G hg]
  let T := model D (H.reader G)
  let g := loss (goal p a G) u
  have ht := sum_le_sum (s:=univ) fun t _ =>
    mul_le_mul_of_nonneg_left (H.good_cut C G u (D.out t) hu) (T.pos n t)
  simp only [mul_add,sum_add_distrib,mul_left_comm _ (C.σ^2),
    mul_left_comm _ (8*k*length k p.d/amp p a)] at ht
  rw [←sum_mul,T.total _ le_rfl,one_mul] at ht
  change C.σ^2*(∑ t, T.mass n t*C.cut (guess k (D.out t).val) G) ≤ 24*k*deviation G +
    8*k*length k p.d/amp p a*(∑ t, T.mass n t*g (D.out t))
  rw [mul_sum,mul_sum]
  exact ht

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma bad_score (D : Tree n p.d) (G : Grid k p.d) (hg : (p.d:ℝ) ≤ deviation G) :
    H.score C D G ≤ 24*k*deviation G := by
  let T := model D (H.reader G)
  have ht := sum_le_sum (s:=univ) fun t _ =>
    mul_le_mul_of_nonneg_left (bad_cut C G hg (D.out t)) (T.pos n t)
  rw [←sum_mul,T.total _ le_rfl,one_mul] at ht
  change C.σ^2*(∑ t, T.mass n t*C.cut (guess k (D.out t).val) G) ≤ _
  rw [mul_sum]
  simpa only [mul_left_comm _ (C.σ^2)] using ht

end Beam

end LongTails.Proofs.PowerMarginPanel
