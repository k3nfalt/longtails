import Mathlib.Tactic

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma scaleAtom {B h H T : ℝ} (bp : 0 < B) (hp : 0 < H) (rise : H ≤ h)
    (lower : -B*(h-H)/32 ≤ T) (upper : T ≤ B*(h-H)/4) :
    ∃ s : ℝ, -(1:ℝ)/32 ≤ s ∧ s ≤ 1/8 ∧
      B*h*((1+s)^2-1)-H*B*s=T ∧
      0 ≤ T/(2*h-H)-B*s ∧ T/(2*h-H)-B*s ≤ B/64 := by
  let f (x : ℝ) := B*h*x^2+B*(2*h-H)*x
  have hh : 0 < h := hp.trans_le rise
  have den : 0 < 2*h-H := by linarith
  have bh := mul_pos bp hh
  have diff := mul_le_mul_of_nonneg_left rise bp.le
  have below : f (-(1:ℝ)/32) ≤ T := by dsimp [f];nlinarith only [lower,bh.le]
  have above : T ≤ f (1/8) := by dsimp [f];nlinarith only [upper,bh.le,mul_pos bp hp]
  have cc : Continuous f := by unfold f;fun_prop
  obtain ⟨s,range,root⟩ := intermediate_value_Icc (by norm_num : -(1:ℝ)/32 ≤ 1/8)
    cc.continuousOn (show T ∈ Set.Icc (f (-(1:ℝ)/32)) (f (1/8)) from ⟨below,above⟩)
  have lo := range.1
  have hi := range.2
  dsimp [f] at root
  have sqcap : s^2 ≤ 1/64 := by
    nlinarith only [mul_nonneg (show 0 ≤ s+1/8 by linarith only [lo]) (sub_nonneg.mpr hi)]
  have d : (T/(2*h-H)-B*s)*(2*h-H)=B*h*s^2 := by
    rw [sub_mul,div_mul_cancel₀ _ den.ne']
    linarith only [root]
  refine ⟨s,lo,hi,by nlinarith only [root],?_,?_⟩
  · apply nonneg_of_mul_nonneg_left _ den
    rw [d];exact mul_nonneg bh.le (sq_nonneg s)
  · apply le_of_mul_le_mul_right (a:=2*h-H) _ den
    rw [d];nlinarith only [mul_le_mul_of_nonneg_left sqcap bh.le,diff]

end
end LogisticRenewal.MixedPilot


namespace LogisticRenewal.MixedPilot
noncomputable section
open Finset

lemma atomEnergyAllowance {ι : Type*} [Fintype ι] (m h : ι → ℝ) {M H a B : ℝ}
    (bp : 0 ≤ B) (ap : 0 < a) (ha : H ≤ a) (ms : ∀ i, 0 ≤ m i)
    (hs : ∀ i, 0 ≤ h i) (order : ∀ i, h i ≤ H) (mass : (∑ i, m i) + B = M)
    (work : (∑ i, m i * h i) + B*a = M*H) :
    (B*a) / 3 + (∑ i, ((2*a-h i)/(2*a-H))^2 * (m i*h i)) ≤ M*H := by
  let d := 2*a-H
  have dp : 0 < d := by dsimp [d]; linarith
  let f i := (2*a-h i)/d
  change (B*a) / 3 + (∑ i, (f i)^2*(m i*h i)) ≤ M*H
  have excess (i : ι) : d * (f i^2 * (m i*h i) - m i*h i) ≤ 3*H*(m i*(H-h i)) := by
    have eqn : f i*d = 2*a-h i := div_mul_cancel₀ _ dp.ne'
    have lo : 1 ≤ f i := (le_div_iff₀ dp).mpr (by dsimp [d]; linarith [order i])
    have hi : f i ≤ 2 := (div_le_iff₀ dp).mpr (by dsimp [d]; linarith [hs i])
    have dif : d*(f i-1) = H-h i := by dsimp [d] at eqn ⊢; linarith
    have aux : d*(f i^2-1) ≤ 3*(H-h i) := calc
      _ = (d*(f i-1))*(f i+1) := by ring
      _ ≤ _ := by rw [dif]; nlinarith only [mul_nonneg (sub_nonneg.mpr (order i)) (sub_nonneg.mpr hi)]
    calc
      _ = (d*(f i^2-1))*(m i*h i) := by ring
      _ ≤ (3*(H-h i))*(m i*h i) := mul_le_mul_of_nonneg_right aux (mul_nonneg (ms i) (hs i))
      _ ≤ _ := by nlinarith only [mul_nonneg (ms i) (sq_nonneg (H-h i))]
  have flow : (∑ i, m i*(H-h i)) = B*(a-H) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    nlinarith only [work,congrArg (fun t:ℝ => t*H) mass]
  have balance := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => excess i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, flow] at balance
  apply le_of_mul_le_mul_left (a:=d) _ dp
  have den : 3*H*(B*(a-H)) ≤ d * (2*(B*a) / 3) := by
    dsimp [d]
    nlinarith only [mul_nonneg bp (sq_nonneg (18*H-11*a)), mul_nonneg bp (sq_nonneg a)]
  nlinarith only [balance, den, congrArg (fun t:ℝ => d*t) work]


lemma atomMassAllowance {ι : Type*} [Fintype ι] (m h : ι → ℝ)
    {M H a B : ℝ} (bp : 0 ≤ B) (hp : 0 ≤ H) (ap : 0 < a) (ha : H ≤ a)
    (mass : (∑ i, m i) + B = M) (work : (∑ i, m i*h i) + B*a = M*H) :
    B/2 + (∑ i, (2*a-h i)/(2*a-H)*m i) ≤ M := by
  have den : 0 < 2*a-H := by linarith only [ap,ha]
  have per i : (2*a-H)*((2*a-h i)/(2*a-H)*m i) = 2*a*m i-m i*h i := by
    field_simp
  have eq : (∑ i, (2*a-H)*((2*a-h i)/(2*a-H)*m i)) = ∑ i, (2*a*m i-m i*h i) :=
    Finset.sum_congr rfl (fun i _ => per i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,← Finset.mul_sum] at eq
  apply le_of_mul_le_mul_left (a:=2*a-H) _ den
  nlinarith only [eq,congrArg (fun v : ℝ => 2*a*v) mass,
    work,mul_nonneg bp hp]

end
end LogisticRenewal.MixedPilot
