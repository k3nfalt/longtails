import LongTails.Proofs.SeparableLogisticDualWeights
import LongTails.Proofs.SeparableLogisticCoverage

open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.SeparableLogisticTripleScores

open SeparableLogisticTrajectory SeparableLogisticCoverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

structure Rows (x : ι → E) (g : ℝ) where
  e : ι → E
  l : ι → ℝ
  w : ι → ℝ
  unit : ∀ i, ‖e i‖=1
  len : ∀ i, l i ∈ Set.Icc g 1
  decomp : ∀ i, x i=l i • e i
  wn : ∀ i, 0 ≤ w i
  ws : ∑ i, w i ≤ 1/g^2
  support : ∀ i, 1 ≤ ∑ j, w j*⟪e j,e i⟫

lemma rows [Nonempty ι] (x : ι → E) (sep : E) {g : ℝ} (hg : 0<g)
    (norm : ∀ i, ‖x i‖ ≤ 1) (unit : ‖sep‖=1) (margin : ∀ i, g ≤ ⟪sep,x i⟫) :
    Nonempty (Rows x g) := by
  let e (i : ι) := ‖x i‖⁻¹ • x i
  have low (i : ι) : g ≤ ‖x i‖ := (margin i).trans <| by
    simpa only [unit,one_mul] using real_inner_le_norm sep (x i)
  have pos (i : ι) := hg.trans_le (low i)
  have normed (i : ι) : ‖e i‖=1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos i)),inv_mul_cancel₀ (pos i).ne']
  have cut (i : ι) : g ≤ ⟪sep,e i⟫ := by
    dsimp only [e]
    rw [real_inner_smul_right,←div_eq_inv_mul,le_div_iff₀ (pos i)]
    exact (mul_le_of_le_one_right hg.le (norm i)).trans (margin i)
  obtain ⟨w,wn,ws,supp⟩ := SeparableLogisticDualWeights.exists_weights e sep hg unit.le cut
  refine ⟨⟨e,fun i => ‖x i‖,w,normed,fun i => ⟨low i,norm i⟩,?_,wn,ws,supp⟩⟩
  intro i
  dsimp only [e]
  rw [smul_smul,mul_inv_cancel₀ (pos i).ne',one_smul]

variable {x : ι → E} {g : ℝ}

namespace Rows

noncomputable def score (z : Rows x g) (B : ℝ) (t : ℕ) (i : ι) :=
  ⟪point x B t,z.e i⟫

noncomputable def used (z : Rows x g) (B : ℝ) (t : ℕ) :=
  ∑ i, coeff x B t i*z.l i

noncomputable def potential (z : Rows x g) (B : ℝ) (t : ℕ) :=
  ∑ i, z.w i*z.score B t i

lemma used_mono (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) : Monotone (z.used B) := by
  intro t u h
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (coeff_mono x B i h)
    (hg.trans (z.len i).1)

lemma used_le (z : Rows x g) (B : ℝ) (t : ℕ) : z.used B t ≤ total x B t :=
  Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (coeff_nonneg x B t i) (z.len i).2

lemma score_sum (z : Rows x g) (B : ℝ) (t : ℕ) (i : ι) :
    z.score B t i=∑ j, coeff x B t j*z.l j*⟪z.e j,z.e i⟫ := by
  rw [score,point_eq,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [z.decomp j,real_inner_smul_left,real_inner_smul_left,mul_assoc]

lemma increase (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) {t u : ℕ} (ht : t ≤ u) :
    z.used B u-z.used B t ≤ z.potential B u-z.potential B t := by
  simp only [potential,used,←Finset.sum_sub_distrib,score_sum,←mul_sub,←sub_mul,
    Finset.mul_sum,Finset.sum_comm (f := fun i j => z.w i*((coeff x B u j - coeff x B t j)*z.l j*⟪z.e j,z.e i⟫))]
  apply Finset.sum_le_sum
  intro j _
  have e : ∀ i, z.w i*((coeff x B u j-coeff x B t j)*z.l j*⟪z.e j,z.e i⟫)=
      ((coeff x B u j-coeff x B t j)*z.l j)*(z.w i*⟪z.e i,z.e j⟫) := by
    intro i; rw [real_inner_comm (z.e j)];ring
  simp only [e,←Finset.mul_sum]
  exact le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr (coeff_mono x B j ht))
    (hg.trans (z.len j).1)) (z.support j)

lemma score_move (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) {t u : ℕ} (ht : t ≤ u) (i : ι) :
    |z.score B u i-z.score B t i| ≤ z.used B u-z.used B t := by
  simp only [score_sum,used,←Finset.sum_sub_distrib,←sub_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  have co := mul_nonneg (sub_nonneg.mpr (coeff_mono x B j ht)) (hg.trans (z.len j).1)
  rw [abs_mul,abs_of_nonneg co]
  apply mul_le_of_le_one_right co
  exact (abs_real_inner_le_norm ..).trans_eq (by rw [z.unit,z.unit,one_mul])

lemma score_zero (z : Rows x g) (B : ℝ) (i : ι) : z.score B 0 i=0 := by
  simp only [score,point,inner_zero_left]

lemma used_zero (z : Rows x g) (B : ℝ) : z.used B 0=0 := by simp [used,coeff]

lemma initial_charge (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) (peak : ∃ i,z.l i=1)
    {t : ℕ} (ht : 1 ≤ t) : 1/2 ≤ z.potential B t := by
  classical
  obtain ⟨i,hi⟩ := peak
  have each (j : ι) : coeff x B 1 j=1/2 := by
    simp [coeff,weight,point,Real.sigmoid_zero]
  have step : 1/2 ≤ z.used B 1 := by
    have lead := Finset.single_le_sum (f := fun j => coeff x B 1 j*z.l j)
      (fun j _ => mul_nonneg (coeff_nonneg ..) (hg.trans (z.len j).1)) (Finset.mem_univ i)
    change 1/2 ≤ ∑ j, coeff x B 1 j*z.l j
    rw [each i,hi,mul_one] at lead
    exact lead
  have rise := z.increase hg B (Nat.zero_le t)
  rw [z.used_zero,sub_zero] at rise
  have zero : z.potential B 0=0 := by simp [potential,score_zero]
  rw [zero,sub_zero] at rise
  exact step.trans ((z.used_mono hg B ht).trans rise)

lemma touched_by (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) {s t : ℕ} (i : ι)
    {τ : ℝ} (touch : ∃ j,s≤j ∧ j≤t ∧ z.score B j i≤τ) :
    z.score B s i ≤ τ+(z.used B t-z.used B s) := by
  obtain ⟨j,hs,ht,cold⟩ := touch
  have walk := (abs_le.mp (z.score_move hg B hs i)).1
  linarith only [walk,cold,z.used_mono hg B ht]

lemma cover (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) {s t : ℕ} {τ : ℝ}
    (touch : ∀ i,∃ j,s≤j ∧ j≤t ∧ z.score B j i≤τ) :
    z.potential B s ≤ (∑ i,z.w i)*(τ+(z.used B t-z.used B s)) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (z.touched_by hg B i (touch i)) (z.wn i)

lemma pair_cover (z : Rows x g) (hg : 0 ≤ g) (B : ℝ) {s t : ℕ} (i j : ι) {τ : ℝ}
    (hi : ∃ k,s≤k ∧ k≤t ∧ z.score B k i≤τ) (hj : ∃ k,s≤k ∧ k≤t ∧ z.score B k j≤τ) :
    z.score B s i+z.score B s j ≤ 2*τ+2*(z.used B t-z.used B s) := by
  linarith only [z.touched_by hg B i hi,z.touched_by hg B j hj]

lemma touch_score (z : Rows x g) (hg : 0 < g) {B θ : ℝ}
    (hB : 0<B) (hθ : 0<θ) (t : ℕ) (i : ι) (hi : i ∈ touch x B θ t) :
    z.score B t i ≤ 1/(g*(B*θ)) := by
  have h := margin_touched x hB hθ t i (Finset.mem_filter.mp hi).2
  conv at h => lhs; rhs; rw [z.decomp i]
  rw [real_inner_smul_right] at h
  change z.l i*z.score B t i ≤ _ at h
  by_cases neg : z.score B t i ≤ 0
  · exact neg.trans (by positivity)
  apply (le_div_iff₀ (mul_pos hg (mul_pos hB hθ))).mpr
  have lim := (le_div_iff₀ (mul_pos hB hθ)).mp h
  nlinarith only [lim,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (z.len i).1 (le_of_not_ge neg)) (mul_pos hB hθ).le]

end Rows
end LongTails.Proofs.SeparableLogisticTripleScores
