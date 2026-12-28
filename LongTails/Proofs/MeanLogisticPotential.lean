import LongTails.Proofs.MeanLogisticVisits

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

open Real

def load (I : Instance p) (v : Point p) := ∑ i, sigmoid (-⟪v,I.val i⟫)
def scaleDist (p : Params) (q : ℝ) := (p.n:ℝ)*q^2*p.R^2
def aim (p : Params) (q : ℝ) (u : Point p) :=
  (4*q*(p.n:ℝ)*p.R^2/p.γ) • u

lemma load_bounds (I : Instance p) (v : Point p) :
    0 ≤ load I v ∧ load I v ≤ p.n :=
  ⟨Finset.sum_nonneg fun _ _ => sigmoid_nonneg _,by
    simpa [load] using Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ =>
      sigmoid_le_one (-⟪v,I.val i⟫))⟩

lemma move_size (_hp : spec.valid p) (I : Instance p) (v : Point p) {q : ℝ}
    (qp : 0 < q) : ‖move I q v - v‖ ≤ q*load I v*p.R := by
  rw [move,update_eq,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  unfold load
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_nonneg qp.le (sigmoid_nonneg (-⟪v,I.val i⟫))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (row_bound I i) h

lemma bounded_product (s : ℝ) : sigmoid (-s) * s ≤ 1 := by
  rw [sigmoid_def, neg_neg,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith [add_one_le_exp s]

lemma potential (hp : spec.valid p) (I : Instance p) {u : Point p}
    (hs : ∀ i, p.γ/2 ≤ ⟪u,I.val i⟫) {q : ℝ} (qp : 0 < q)
    (big : 8 ≤ q*p.R^2) (v : Point p) :
    let z := aim p q u
    let d := scaleDist p q
    ‖move I q v-z‖^2 + 3*d*load I v ≤ ‖v-z‖^2 + d/4 := by
  intro z d
  have ⟨gp,rp,_⟩ := geom hp
  have np : 0 < (p.n:ℝ) := by positivity
  obtain ⟨a,b⟩ := load_bounds I v
  have ds : ‖move I q v-v‖^2 ≤ d * load I v := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (move_size hp I v qp) 2).trans
    unfold d scaleDist
    linarith only [mul_le_mul_of_nonneg_right b
      (by positivity : 0 ≤ load I v * q^2 * p.R^2)]
  have inner : ⟪v-z,move I q v-v⟫ ≤ (p.n:ℝ)*q - 2*d * load I v := by
    rw [move,update_eq,add_sub_cancel_left,inner_sum]
    apply le_trans (b := ∑ i, (q - 2*d*sigmoid (-⟪v,I.val i⟫)))
    · apply Finset.sum_le_sum
      intro i _
      have s : 2*d ≤ q * ⟪z,I.val i⟫ := by
        unfold z aim
        rw [real_inner_smul_left]
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hs i) (by positivity : 0 ≤ 4*q*(p.n:ℝ)*p.R^2/p.γ)) qp.le)
        unfold d scaleDist
        field_simp
        norm_num
      rw [real_inner_smul_right,inner_sub_left]
      linarith only [mul_le_mul_of_nonneg_left (bounded_product ⟪v,I.val i⟫) qp.le,
        mul_le_mul_of_nonneg_right s (sigmoid_nonneg (-⟪v,I.val i⟫))]
    simp [load,Finset.sum_sub_distrib,Finset.mul_sum]
  have e : 2*((p.n:ℝ)*q) ≤ d/4 := by
    unfold d scaleDist
    linarith only [mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (p.n:ℝ)*q)]
  have r := norm_add_sq_real (v-z) (move I q v-v)
  rw [show v-z+(move I q v-v) = move I q v-z by abel] at r
  linarith only [ds,inner,e,r]

lemma high_load (hp : spec.valid p) (I : Instance p) (v : Point p)
    (miss : p.ε/2 < loss I.val v) (far : ¬near I v) : 1/2 ≤ load I v := by
  have ⟨_,_,ep,hh⟩ := geom hp
  by_cases bad : ∃ i, ⟪v,I.val i⟫ ≤ 0
  · obtain ⟨i,h⟩ := bad
    have b := sigmoid_le (neg_nonneg.mpr h)
    rw [sigmoid_zero] at b
    rw [one_div]
    exact b.trans (Finset.single_le_sum (f := fun j => sigmoid (-⟪v,I.val j⟫))
      (fun j _ => sigmoid_nonneg _) (Finset.mem_univ i))
  push Not at bad
  have e (i) : log (1+exp (-⟪v,I.val i⟫)) ≤ p.ε/2 := by
    have g : H p < ⟪v,I.val i⟫ := by
      have h : H p < |⟪v,I.val i⟫| := lt_of_not_ge fun u => far ⟨i,u⟩
      rwa [abs_of_pos (bad i)] at h
    have a := log_le_sub_one_of_pos (by positivity : 0 < 1+exp (-⟪v,I.val i⟫))
    apply le_trans a
    rw [add_sub_cancel_left,exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    unfold H at g
    rw [div_lt_iff₀ ep] at g
    linarith only [g,mul_le_mul_of_nonneg_left (add_one_le_exp ⟪v,I.val i⟫) ep.le,ep]
  exfalso
  apply miss.not_ge
  rw [loss,div_le_iff₀ (by positivity),mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)

end

end LongTails.Proofs.MeanLogistic
