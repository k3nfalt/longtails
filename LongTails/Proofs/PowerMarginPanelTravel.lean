import LongTails.Proofs.PowerMarginPanelCharge
import LongTails.Proofs.PowerMarginPanelGoal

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

noncomputable def travel (k : ℕ) (L : ℝ) (x : Point d) (W : Grid k d) :=
  L + ∑ i, charge L (embed i x) W

omit [NeZero k] in
lemma travel_pos (L : ℝ) (hL : 0 ≤ L) (x : Point d) (W : Grid k d) :
    0 ≤ travel k L x W :=
  add_nonneg hL (sum_nonneg fun i _ => by unfold charge; positivity)

omit [NeZero k] in
attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma travel_int (L : ℝ) (hk : (k:ℝ) ≤ exp L) (x : Ball d) :
    Integrable (travel k L x.val) (stdGaussian (Grid k d)) ∧
    (∫ W, travel k L x.val W ∂stdGaussian (Grid k d)) ≤ L+6 := by
  have h (i : Fin k) := charge_int L (embed i x.val) (by
    rw [embed_norm]; exact mem_closedBall_zero_iff.mp x.property)
  have hs := integrable_finsetSum (s:=univ) fun i _ => (h i).1
  refine ⟨(integrable_const _).add hs,?_⟩
  unfold travel
  rw [integral_add (integrable_const _) hs,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ fun i _ => (h i).1]
  apply add_le_add_right
  refine le_trans (sum_le_sum (s:=univ) fun i _ => (h i).2) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,exp_neg,←mul_assoc]
  exact mul_le_of_le_one_left (by norm_num) (by rw [←div_eq_mul_inv,div_le_one (exp_pos L)]; exact hk)

lemma peak_move (L : ℝ) (x : Point d) (G W : Grid k d)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |peak x G - peak x (G-s • W)| ≤ travel k L x W := by
  have h (i : Fin k) : |⟪x,G i⟫-⟪x,(G-s • W) i⟫| ≤ travel k L x W := by
    rw [←embed_inner,←embed_inner,←inner_sub_right,sub_sub_cancel,
      real_inner_smul_right,abs_mul,abs_of_nonneg hs.1]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hs.2) ?_
    exact (charge_ge L _ _).trans (add_le_add_right
      (single_le_sum (f:=fun j => charge L (embed j x) W)
        (fun _ _ => by unfold charge; positivity) (mem_univ i)) _)
  obtain ⟨i,hi⟩ := expose G x
  obtain ⟨j,hj⟩ := expose (G-s • W) x
  rw [abs_le]
  constructor <;> linarith only [hi,hj,peak_ge G x j,peak_ge (G-s • W) x i,
    (abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

end Beam

end LongTails.Proofs.PowerMarginPanel
