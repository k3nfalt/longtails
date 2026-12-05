import LongTails.Proofs.SeparableLogisticIsotonic.PoolClamping

namespace LogisticRenewal.MixedPilot
noncomputable section
open Finset

lemma prefixCap (v w : ℕ → ℝ) (n : ℕ) {D : ℝ} (dp : 0 ≤ D)
    (wn : ∀ i, 0 ≤ w i) (left : w 0 ≤ 1) (wm : Antitone w)
    (prior : ∀ k ≤ n, (∑ i ∈ range k, v i) ≤ D) :
    (∑ i ∈ range n, w i*v i) ≤ D := by
  cases n with
  | zero => simpa using dp
  | succ n =>
    let init i := if i=0 then D else 0
    have initial (j : ℕ) : (∑ i ∈ range (j+1), init i) = D := by simp [init]
    have diff (j : ℕ) (inside : j ≤ n+1) : 0 ≤ ∑ i ∈ range j, (init i-v i) := by
      cases j with
      | zero => simp
      | succ j => rw [sum_sub_distrib,initial]; exact sub_nonneg.mpr (prior _ inside)
    have pay := Motif.abel_pos (n+1) (fun i => init i-v i) w (wn _) wm diff
    simp_rw [mul_sub] at pay
    rw [sum_sub_distrib] at pay
    have winit : (∑ i ∈ range (n+1), w i*init i) = w 0*D := by
      simp [init,mul_ite]
    rw [winit] at pay
    linarith only [pay,mul_le_mul_of_nonneg_right left dp]

lemma priceAt (x h : ℕ → ℝ) {k : ℕ} {H D : ℝ} (dp : 0 ≤ D)
    (hp : 0 < H) (pos : ∀ i, 0 < h i) (hm : Antitone h)
    (prior : ∀ j ≤ k, (∑ i ∈ range j, x i/h i) ≤ D) :
    (∑ i ∈ range k, x i / max (h i) H) ≤ D := by
  let w i := min 1 (h i/H)
  have wn i : 0 ≤ w i := le_min zero_le_one (div_nonneg (pos i).le hp.le)
  have wm : Antitone w := fun i j ij => min_le_min_left _ (div_le_div_of_nonneg_right (hm ij) hp.le)
  have alg i : w i * (x i/h i) = x i / max (h i) H := by
    by_cases order : h i ≤ H
    · simp only [w,min_eq_right ((div_le_one hp).mpr order),max_eq_right order]
      field_simp [(pos i).ne']
    · have ord := le_of_not_ge order
      simp [w,min_eq_left ((one_le_div hp).mpr ord),max_eq_left ord]
  simpa only [alg] using prefixCap (fun i => x i/h i) w k dp wn (min_le_left ..) wm prior

lemma rollbackPrice {S X H D old r C : ℝ} (hp : 0 < H) (safe : S ≤ D)
    (rent : old+r ≤ C) (proxy : ℝ) (price : proxy ≤ r+min 0 X/H+520) :
    S+min 0 X/H ≤ D ∧ old+S+proxy ≤ C+D+520 := by
  have erased : min 0 X/H ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_left ..) hp.le
  constructor <;> linarith only [safe,rent,price,erased]

end
end LogisticRenewal.MixedPilot
