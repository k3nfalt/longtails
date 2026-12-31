import LongTails.Proofs.PowerMarginFacets

namespace LongTails.Proofs.PowerMarginCentered

open Finset Real PowerMarginRectangle PowerMarginFacets
open OracleTemplate.MatrixGeneralizedZO (sgnR signVec)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open scoped RealInnerProductSpace

abbrev Frame (k d : ℕ) := Profile k d × (Fin d → Bool)

variable {k d : ℕ}

noncomputable def target (x : Frame k d) := initialVector x.2

noncomputable def offset (x : Frame k d) := (k:ℝ)⁻¹ • (target x - agg x.1)

def toggle (t a : Bool) := if t then !a else a

def twist (θ u : Fin d → Bool) := fun j => toggle (θ j) (u j)

def rotate (i : Fin k) (θ : Fin d → Bool) (x : Frame k d) : Frame k d :=
  let s := fun j => θ j && (x.1 i j == x.2 j)
  (Function.update x.1 i (twist s (x.1 i)),twist s x.2)

lemma involution (i : Fin k) (θ : Fin d → Bool) :
    Function.Involutive (rotate (k:=k) (d:=d) i θ) := by
  intro x
  refine Prod.ext ?_ ?_
  · funext j l
    by_cases h : j = i
    · subst j
      simp only [rotate,Function.update_self,twist]
      cases θ l <;> cases x.1 i l <;> cases x.2 l <;> rfl
    simp [rotate,h]
  · funext l
    simp only [rotate,Function.update_self,twist]
    cases θ l <;> cases x.1 i l <;> cases x.2 l <;> rfl

lemma fixed (x : Frame k d) (i j : Fin k) (h : j ≠ i) (θ : Fin d → Bool) :
    vec (rotate i θ x).1 j = vec x.1 j := by simp [rotate,vec,h]

lemma paired (i : Fin k) (θ : Fin d → Bool) (x : Frame k d) :
    target (rotate i θ x) + vec (rotate i θ x).1 i =
      initialVector (twist θ x.2) + initialVector (twist θ (x.1 i)) ∧
    target (rotate i θ x) - vec (rotate i θ x).1 i = target x - vec x.1 i := by
  constructor <;> ext j <;>
    simp only [rotate,vec,target,Function.update_self,initialVector,PiLp.add_apply,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,signVec,twist] <;>
    cases θ j <;> cases x.1 i j <;> cases x.2 j <;> norm_num [toggle,sgnR,add_comm]

lemma invariant (i : Fin k) (θ : Fin d → Bool) (x : Frame k d) :
    offset (rotate i θ x) = offset x := by
  have he : ∑ j ∈ univ.erase i, vec (rotate i θ x).1 j =
      ∑ j ∈ univ.erase i, vec x.1 j :=
    sum_congr rfl fun j hj => fixed _ _ _ (mem_erase.mp hj).1 _
  rw [offset,offset,agg,agg,← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (vec x.1)
    (mem_univ i),he,← sub_sub,← sub_sub,(paired i θ x).2]

variable [NeZero k]

noncomputable def level (x : Frame k d) (z : Point d) :=
  height x.1 z + ⟪offset x,z⟫

noncomputable def goal (a : ℝ) (x : Frame k d) (z : Point d) := -a*level x z

lemma upper (x : Frame k d) (z : Point d) : k*level x z ≤ ⟪target x,z⟫ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
  have h := sum_le_sum (s:=univ) fun i _ => low x.1 z i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_inner] at h
  rw [level,mul_add,offset,real_inner_smul_left,mul_inv_cancel_left₀ hp.ne',inner_sub_left]
  unfold agg
  linarith only [h]

lemma offset_bound (hd : 0 < d) (x : Frame k d) : ‖offset x‖ ≤ 2 := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hu := norm_sum_le (univ : Finset (Fin k)) (vec x.1)
  simp only [vec,initialVector_norm hd,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hu
  rw [offset,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by linarith : 0 < (k:ℝ))]
  apply (norm_sub_le _ _).trans
  rw [target,initialVector_norm hd]
  unfold agg vec
  linarith only [hk,hu]

lemma level_bound (hd : 0 < d) (x : Frame k d) (z : Ball d) : |level x z.val| ≤ 3 := by
  obtain ⟨i,h⟩ := minimizing x.1 z.val
  rw [level,h]
  apply (abs_add_le _ _).trans
  have hh := (abs_real_inner_le_norm (offset x) z.val).trans (mul_le_mul (offset_bound hd x)
    (mem_closedBall_zero_iff.mp z.property) (norm_nonneg _) (by norm_num))
  linarith only [hh,PowerMarginFacets.range hd x.1 i z]

lemma admissible_convex {a : ℝ} (ha : 0 ≤ a) (x : Frame k d) :
    ConvexOn ℝ (Ball d) (goal a x) := by
  refine ⟨convex_closedBall _ _,?_⟩
  intro z hz w hw u v hu hv huv
  have h := (PowerMarginFacets.convex ha x.1).2 hz hw hu hv huv
  simp only [goal,level,facet,inner_add_right,real_inner_smul_right,smul_eq_mul] at *
  linarith only [h]

lemma lip (hd : 0 < d) {a : ℝ} {G : NNReal} (ha : 0 ≤ a) (hg : 3*a ≤ G)
    (x : Frame k d) : LipschitzOnWith G (goal a x) (Ball d) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  have hh := (PowerMarginFacets.lipschitz (G:=1) (a:=1) hd zero_le_one (by simp) x.1)
    |>.dist_le_mul z hz w hw
  simp only [NNReal.coe_one,one_mul,Real.norm_eq_abs,dist_eq_norm,facet,neg_mul,
    neg_sub_neg] at hh
  rw [Real.dist_eq,dist_eq_norm,goal,goal,← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha,
    level,level,add_sub_add_comm,← inner_sub_right]
  have ht := (abs_real_inner_le_norm (offset x) (z-w)).trans
    (mul_le_mul_of_nonneg_right (offset_bound hd x) (norm_nonneg _))
  have h₁ : |height x.1 z-height x.1 w| ≤ ‖z-w‖ := by
    rw [abs_sub_comm]; exact hh
  nlinarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg (z-w)),
    mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ ht)) ha]

end LongTails.Proofs.PowerMarginCentered
