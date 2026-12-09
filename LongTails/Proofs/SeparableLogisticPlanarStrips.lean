import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticPlanarShooting

namespace LongTails.Proofs.SeparableLogisticPlanarStrips

noncomputable def q (B s : ℝ) := Real.sigmoid (-(B*s))

lemma q_tail {B s : ℝ} : q B s ≤ Real.exp (-(B*s)) := by
  rw [q,Real.sigmoid,neg_neg,Real.exp_neg,inv_le_inv₀ (by positivity) (by positivity)]
  linarith

lemma forward {A z B r d v G : ℝ} (hA : 0 < A) (hAs : A ≤ 1/200) (hB : 0 < B)
    (hl : 1/2 ≤ r) (hl' : r ≤ 2) (hd : 1/2 ≤ d) (hd' : d ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hG : 0 ≤ G) (hG' : G ≤ 1/100)
    (hexp : Real.exp (-(B*(A/32))) ≤ A/100)
    (hq : A/10 ≤ q B (A-z)) (hq' : q B (A-z) ≤ 8*A) :
    let u := q B (A-z)
    let w := q B (A+r*z)
    let a := A+G*(u+w)
    let y := -r*z+d*u-v*w
    A ≤ a ∧ a ≤ (1+9*G)*A ∧
      (u=A/10 → q B (a-y) ≤ a/10) ∧ (u=8*A → 8*a ≤ q B (a-y)) := by
  let u := q B (A-z)
  let w := q B (A+r*z)
  let a := A+G*(u+w)
  let y := -r*z+d*u-v*w
  change A ≤ a ∧ a ≤ (1+9*G)*A ∧ (u=A/10 → q B (a-y) ≤ a/10) ∧ _
  have hp : 0 ≤ A-z := by
    by_contra! hn
    have hh := Real.sigmoid_le (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le hn.le))
    rw [Real.sigmoid_zero] at hh
    change q B (A-z) ≤ _ at hq'
    change (2:ℝ)⁻¹ ≤ q B (A-z) at hh
    linarith
  have hnear : A-z ≤ A/32 := by
    by_contra! hn
    have hloss := @q_tail B (A-z)
    have horder := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hn.le hB.le))
    linarith
  have hz : 0 ≤ z := by linarith
  have hg : w ≤ A/100 := by
    apply (@q_tail B (A+r*z)).trans
    apply le_trans _ hexp
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (show 0 ≤ r by linarith) hz]) hB.le)
  have hw : 0 ≤ w := Real.sigmoid_nonneg _
  have hu : 0 ≤ u := Real.sigmoid_nonneg _
  have ha : A ≤ a := by dsimp only [a]; linarith only [mul_nonneg hG (add_nonneg hu hw)]
  have ha' : a ≤ (1+9*G)*A := by
    change u ≤ _ at hq'
    dsimp only [a]
    nlinarith only [mul_le_mul_of_nonneg_left (show u+w ≤ 9*A by linarith) hG]
  refine ⟨ha,ha',?_,?_⟩
  · intro hlo
    have hy : y ≤ 0 := by
      dsimp only [y]
      have h₁ := mul_le_mul_of_nonneg_right hl hz
      have h₂ := mul_le_mul_of_nonneg_right hd' hu
      nlinarith only [h₁,h₂,hlo,hnear,mul_nonneg hv hw,hA]
    apply (@q_tail B (a-y)).trans
    exact ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (show A/32 ≤ a-y by linarith) hB.le))).trans hexp).trans (by linarith)
  · intro hhi
    have hbound : a ≤ (11/10)*A := by
      nlinarith only [ha',hA,mul_le_mul_of_nonneg_right hG' hA.le]
    have hy : a ≤ y := by
      dsimp only [y]
      nlinarith only [hbound,mul_le_mul_of_nonneg_right hl' hz,hp,mul_le_mul_of_nonneg_right hd hu,
        mul_le_mul_of_nonneg_right hv' hw,hg,hhi,hA]
    have hh := Real.sigmoid_le (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hy)))
    rw [Real.sigmoid_zero] at hh
    change (2:ℝ)⁻¹ ≤ q B (a-y) at hh
    exact (show 8*a ≤ (2:ℝ)⁻¹ by linarith).trans hh

end LongTails.Proofs.SeparableLogisticPlanarStrips
