import LongTails.Proofs.PowerMarginPanelScore
import LongTails.Proofs.PowerMarginPanelTrue
import LongTails.Proofs.PowerMarginPanelInformation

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
lemma score_int (D : Tree n p.d) :
    Integrable (H.score C D) (stdGaussian (Grid k p.d)) :=
  (C.error_light (H.watch D k) (fun t => guess k (D.out t).val)).integrable.const_mul _

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma score_bound (D : Tree n p.d) (hl : C.Limit k p.d n)
    (hd : C.δ = 1024*C.L^2*noise p a) (ht : 8*(n:ℝ) ≤ exp (p.β*C.L)) :
    C.σ^2*(k*(p.d:ℝ)/256) ≤ ∫ G, H.score C D G ∂stdGaussian (Grid k p.d) := by
  let T := H.watch D k
  let x (t : Tape n) := guess k (D.out t).val
  have hr : C.Runs D T (H.powerSignal C hd) := by intro G i t; rfl
  have hx (t : Tape n) : ‖x t‖ ≤ exp C.L := by
    refine (guess_norm (D.out t)).trans ?_
    exact sqrt_le_iff.mpr ⟨(exp_pos _).le,hl.hd.trans
      (le_self_pow₀ (one_le_exp_iff.mpr C.pos.le) (by decide))⟩
  have hc (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : T.Cost s (C.δ^2) := by
    rw [hd]
    exact H.bill D C.L C.one hl.hk s hs
  unfold score
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (C.information D T x _ hl hx hr (H.tiny C hd ht)
    (hc C.s ⟨C.spos.le,C.small⟩) (hc 1 ⟨zero_le_one,le_rfl⟩)) (sq_nonneg _)

variable {α : Type} [Fintype α] (T : α → Tree n p.d) (w : α → ℝ)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma total_score (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hl : C.Limit k p.d n) (hd : C.δ = 1024*C.L^2*noise p a)
    (ht : 8*(n:ℝ) ≤ exp (p.β*C.L)) :
    C.σ^2*(k*(p.d:ℝ)/256) ≤ ∫ G, ∑ j, w j*H.score C (T j) G ∂stdGaussian (Grid k p.d) := by
  have hi (j : α) (_ : j ∈ univ) := (H.score_int C (k:=k) (T j)).const_mul (w j)
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]
  have he := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (H.score_bound C (T j) hl hd ht) (hw j)
  rwa [←sum_mul,hw',one_mul] at he

end Beam

end LongTails.Proofs.PowerMarginPanel
