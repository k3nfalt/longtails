import LongTails.Proofs.PowerMarginReadout

open MeasureTheory OracleTemplate Finset Real Module
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginContrast

open PowerMarginPrefix PowerMarginLink PowerMarginPolicy PowerMarginExecution
  PowerMarginHash PowerMarginRequest PowerMarginResponse PowerMarginBackdrop PowerMarginTerrain
  PowerMarginLogBook PowerMarginRegistry PowerMarginValley PowerMarginTube

variable {d n : ℕ} {p : Params} {a τ : ℝ} {M : Model}

variable (B : Grid d) (U : Split p.d d) (A : Space d →L[ℝ] Space d)
  (T : Tree n p.d) (H : Scale p M d a τ) {x : B.E}

variable {B A}

lemma lower (H : Scale p M d a τ) (hx : B.Fit x) (hA : ‖A‖ ≤ 1)
    {u : Ball p.d} (hu : IsMinOn (goal B U A a τ x) (Ball p.d) u.val)
    (t : Tape n) :
    a*τ*(3/16 + ⟪B.direction x,output U A T τ t⟫) ≤
      loss (goal B U A a τ x) u (T.out t) := by
  have he := display hx.2.1 hx.2.2 (U.X (T.out t).val) (axis U A τ (T.out t).val)
    (B.direction x)
  obtain ⟨z,hz⟩ := low U hx.2.1 hx.2.2 hA hx.1.1 H.ha H.ht
  have hm : goal B U A a τ x u.val ≤ -(a*τ)/5 := (hu z.property).trans hz
  rw [output,real_inner_smul_right,real_inner_comm]
  change _ ≤ goal B U A a τ x (T.out t).val - _
  have ho := mul_le_mul_of_nonneg_left he (mul_pos H.ha H.ht).le
  unfold goal PowerMarginTerrain.scene at hm ⊢
  linarith only [hm,ho,mul_pos H.ha H.ht]

lemma outcome (H : Scale p M d a τ) (hx : B.Fit x) (hA : ‖A‖ ≤ 1)
    (hψ : Transfer p (power p)) (hs : M.δ*M.γ^p.β*n ≤ 1/128)
    {u : Ball p.d} (hu : IsMinOn (goal B U A a τ x) (Ball p.d) u.val) :
    a*τ*(1/8 + B.signal (req U T) A H.ht M (output U A T τ) x) ≤
      gain T (chance hψ (goal B U A a τ x)) (loss (goal B U A a τ x) u) := by
  let f := fun t => ⟪B.direction x,output U A T τ t⟫
  let V := PowerMarginPolicy.model T (chance hψ (goal B U A a τ x))
  have hf (t : Tape n) : |f t| ≤ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (output_small U A T τ t)).trans hx.1.2)
  have he := Trial.value _ _ (PowerMarginContrast.near U T H hx hA hψ) hf
    (g:=f) (c:=0) (fun _ => by simp) (by norm_num)
  calc
    _ ≤ a*τ*(3/16 + ∑ t, V.mass n t*f t) := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos H.ha H.ht).le
      change 1/8 + ∑ t, ((B.expmt (req U T) A H.ht M).trial x).mass n t*f t ≤ _
      unfold V
      linarith only [he,hs]
    _ = ∑ t, V.mass n t * (a*τ*(3/16 + f t)) := by
      simp_rw [mul_left_comm (V.mass _ _) (a*τ),←mul_sum,mul_add,sum_add_distrib,←sum_mul,
        V.total _ le_rfl,one_mul]
      ring
    _ ≤ _ := sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (lower U T H hx hA hu t) (V.pos n t)

end LongTails.Proofs.PowerMarginContrast
