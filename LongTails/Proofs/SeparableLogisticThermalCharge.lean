import LongTails.Proofs.SeparableLogisticColdScore

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalCharge

open SeparableLogisticTrajectory SeparableLogisticTripleScores

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B : ℝ}

lemma initial_cost (s k : ℕ) {κ D : ℝ} (bp : 0<B) (kp : 0<κ)
    (active : ∀ j<k,κ/B≤∑ i,weight x B (s+j) i)
    (cap : total x B (s+k)-total x B s≤D/B) : (k:ℝ)≤D/κ := by
  have mass (j : ℕ) (hj : j≤k) : (j:ℝ)*(κ/B)≤total x B (s+j)-total x B s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,←Nat.add_assoc,total_succ]
      linarith only [ih (by omega),active j (by omega)]
  rw [le_div_iff₀ kp]
  have paid := (mass k le_rfl).trans cap
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right bp] at paid
  exact paid

lemma raw_dual [Nonempty ι] (z : Rows x g) {u : E} (gp : 0<g) (unit : ‖u‖≤1)
    (sep : ∀ i,g≤⟪u,x i⟫) :
    ∃ z' : Rows x g,z'.e=z.e ∧ z'.l=z.l ∧ ∀ B t,total x B t≤z'.potential B t := by
  obtain ⟨v,vn,vs,vh⟩ := SeparableLogisticDualWeights.exists_weights x u gp unit sep
  let w (i : ι) := v i*z.l i
  have non (i : ι) : 0≤w i := mul_nonneg (vn i) (gp.le.trans (z.len i).1)
  have small : ∑ i,w i≤1/g^2 := (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (vn i) (z.len i).2)).trans vs
  have support (i : ι) : 1≤z.l i*∑ j,w j*⟪z.e j,z.e i⟫ := by
    have f (j : ι) : v j*⟪x j,x i⟫=z.l i*(w j*⟪z.e j,z.e i⟫) := by
      rw [z.decomp j,z.decomp i,real_inner_smul_left,real_inner_smul_right];dsimp [w];ring
    rw [Finset.mul_sum]
    simpa only [f] using vh i
  have normed (i : ι) : 1≤∑ j,w j*⟪z.e j,z.e i⟫ := by
    have pos : 0≤∑ j,w j*⟪z.e j,z.e i⟫ := by
      by_contra! neg
      have := mul_neg_of_pos_of_neg (gp.trans_le (z.len i).1) neg
      linarith only [support i,this]
    exact (support i).trans (mul_le_of_le_one_left pos (z.len i).2)
  let y : Rows x g := {z with w:=w,wn:=non,ws:=small,support:=normed}
  refine ⟨y,rfl,rfl,?_⟩
  intro η t
  rw [Rows.potential];simp only [Rows.score_sum]
  change (∑ i,coeff x η t i)≤∑ i,w i*∑ j,coeff x η t j*z.l j*⟪z.e j,z.e i⟫
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have cost := mul_le_mul_of_nonneg_left (support i) (coeff_nonneg x η t i)
  rw [mul_one,Finset.mul_sum,Finset.mul_sum] at cost
  refine cost.trans_eq (Finset.sum_congr rfl ?_)
  intro j _
  rw [real_inner_comm (z.e j)];ring

end LongTails.Proofs.SeparableLogisticThermalCharge
