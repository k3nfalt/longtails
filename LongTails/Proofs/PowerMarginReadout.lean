import LongTails.Proofs.PowerMarginContrast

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

noncomputable def point (z : Ball p.d) : Entry d := (U.X z.val,(4:ℝ) • U.Y z.val)

noncomputable def req : Request n d where
  x i t o := point U (if o then (T.ask i t).1 else (T.ask i t).2)
  past i t u he := by dsimp only; rw [T.online i t u he]
  small i t o := by
    apply (U.left _).trans
    exact mem_closedBall_zero_iff.mp (Subtype.property (if o then (T.ask i t).1 else (T.ask i t).2))

noncomputable def output (τ : ℝ) (t : Tape n) :=
  cutoff (axis U A τ (T.out t).val)^2 • U.X (T.out t).val

lemma output_small (τ : ℝ) (t : Tape n) : ‖output U A T τ t‖ ≤ 1 := by
  unfold output
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  obtain ⟨h,h'⟩ := unit_cap (axis U A τ (T.out t).val)
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h h')).trans
    ((U.left _).trans (mem_closedBall_zero_iff.mp (T.out t).property))

noncomputable def goal (a τ : ℝ) (x : B.E) :=
  PowerMarginTerrain.scene U A (B.direction x) (B.smallField x) (B.largeField x) a τ

variable {B A}

lemma range (H : Scale p M d a τ) (hx : B.Fit x) (hA : ‖A‖ ≤ 1) (z w : Ball p.d) :
    |goal B U A a τ x z.val-goal B U A a τ x w.val| ≤ 2^32*a := by
  have hh := H.ha
  let g : NNReal := ⟨2^31*a,by positivity⟩
  have h := lipschitz_scene U hx.2.1 hx.2.2 hx.1.2 H.ha H.ht H.ht' hA
    (G:=g) le_rfl
  have hl := h.dist_le_mul _ z.property _ w.property
  rw [Real.dist_eq] at hl
  have ht : dist z.val w.val ≤ 2 := by
    have hd := dist_triangle z.val 0 w.val
    rw [dist_comm 0 w.val] at hd
    have he : dist z.val 0 ≤ 1 := z.property
    have hf : dist w.val 0 ≤ 1 := w.property
    linarith
  exact hl.trans ((mul_le_mul_of_nonneg_left ht g.property).trans_eq
    (by change 2^31*a*2 = (2:ℝ)^32*a; ring))

lemma normalized (H : Scale p M d a τ) (x : B.E) (A : Space d →L[ℝ] Space d)
    (i : Fin n) (t : Tape n) :
    goal B U A a τ x (T.ask i t).1.val - goal B U A a τ x (T.ask i t).2.val =
    a*τ/√d * (B.expmt (req U T) A H.ht M).gap i t x := by
  have hd := H.hd
  rw [B.gap_eq _ _ _ _ hd,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  change a*τ*(B.scene A τ x (point U (T.ask i t).1)-268435456) -
    a*τ*(B.scene A τ x (point U (T.ask i t).2)-268435456) = _
  rw [←mul_sub,sub_sub_sub_cancel_right]
  rfl

lemma near (H : Scale p M d a τ) (hx : B.Fit x) (hA : ‖A‖ ≤ 1)
    (hψ : Transfer p (power p)) (i : Fin n) (t : Tape n) (o : Bool) :
    |((B.expmt (req U T) A H.ht M).trial x).p i t o -
      (model T (chance hψ (goal B U A a τ x))).p i t o| ≤ M.δ*M.γ^p.β := by
  have he := H.link (range U H hx hA (T.ask i t).1 (T.ask i t).2)
    (normalized U T H x A i t)
  cases o <;> simp only [PowerMarginForest.Forest.trial,bit,PowerMarginForest.polarity,
    PowerMarginLogit.chance,PowerMarginPolicy.model,PowerMarginExecution.chance,show (B.expmt (req U T) A H.ht M).m = M from rfl,ite_true,Bool.false_eq_true,ite_false] <;>
    rw [abs_le] <;> constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

end LongTails.Proofs.PowerMarginContrast
