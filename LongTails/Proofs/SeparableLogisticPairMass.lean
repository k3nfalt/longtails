import LongTails.Proofs.SeparableLogisticTriplePair

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairMass

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g : ℝ}

lemma mass_total (z : Rows x g) (hg : 0≤g) {B : ℝ} {s h : ℕ} (le : s≤h) (e : Fin 3≃ι) :
    mass z B s h (e 1)≤z.l (e 1)*(total x B h-total x B s) := by
  have up : coeff x B h (e 1)-coeff x B s (e 1)≤total x B h-total x B s := by
    dsimp only [total];rw [←Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f:=fun i => coeff x B h i-coeff x B s i)
      (fun i _ => sub_nonneg.mpr (coeff_mono x B i le)) (Finset.mem_univ _)
  dsimp only [mass];rw [mul_comm];apply mul_le_mul_of_nonneg_left up
  exact hg.trans (z.len _).1

lemma last_contact (z : Rows x g) {B τ : ℝ} {s t h : ℕ} (st : s≤t) (th : t≤h)
    (e : Fin 3≃ι) (hg : 0≤g) (start : 0≤z.score B s (e 0)) (touch : z.score B h (e 0)≤τ) :
    z.used B t-z.used B s ≤ τ+2*(mass z B s h (e 1))+2*(mass z B s h (e 2)) := by
  have sh := st.trans th
  have mpos (i : Fin 3) : 0≤mass z B s h (e i) :=
    mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ sh)) (hg.trans (z.len _).1)
  have move := score_change z B s h (e 0)
  rw [sum_three e,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at move
  have full := total_mass z B s h
  rw [sum_three e] at full
  have a := mul_le_mul_of_nonneg_left (abs_le.mp (corr z (e 1) (e 0))).1 (mpos 1)
  have b := mul_le_mul_of_nonneg_left (abs_le.mp (corr z (e 2) (e 0))).1 (mpos 2)
  linarith only [move,full,a,b,start,touch,z.used_mono hg B th]

end LongTails.Proofs.SeparableLogisticPairMass
