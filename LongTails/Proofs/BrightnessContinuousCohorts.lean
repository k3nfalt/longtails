import LongTails.Proofs.BrightnessNativeInitialization

open scoped RealInnerProductSpace

namespace LongTails.Proofs.BrightnessContinuousCohorts

open LongTails.Setups
open BrightnessRotationRaw (Cohort)
open TwoSampleQuadraticPerceptron (Features shift)
open ManySampleConvolutionalPerceptron (axis)
open ManySampleConvolutionalPerceptronGeometry (axis_inner)
open TwoSampleQuadraticPerceptronEmbedding (inner_eq_sum shift_apply)

lemma two_row_family (b : ℝ) (hb : 1 ≤ b) :
    ∃ X : Cohort, X.Regular ∧ X.n = 2 ∧ X.dc X.i = 1 ∧ X.dc X.j = -b := by
  let e := axis 2
  let z : Features 2 := WithLp.toLp 2 ![1,-1]
  have he : ⟪e,e⟫ = 1 := axis_inner (by decide)
  have hz : ⟪e,z⟫ = 0 := by
    rw [inner_eq_sum,Fin.sum_univ_two]
    simp [e,z,ManySampleConvolutionalPerceptron.axis,TwoSampleQuadraticPerceptron.ones]
  have hzz : ⟪z,z⟫ = 2 := by
    rw [inner_eq_sum,Fin.sum_univ_two]
    norm_num [z]
  have hnorm : ‖z‖ = Real.sqrt 2 := by rw [norm_eq_sqrt_real_inner,hzz]
  have hshift : shift z = -z := by
    ext i
    fin_cases i
    · rfl
    · change (1:ℝ) = -(-1)
      norm_num
  let t : Fin 2 → ℝ := ![1,-b]
  let x := fun i : Fin 2 => z + t i • e
  let X : Cohort := ⟨2,2,x,0,1,b/(1+b),2*(1+b),4,1/4,1,1,2⟩
  have hdc (i : Fin 2) : X.dc i = t i := by
    change ⟪e,z+t i • e⟫ = t i
    rw [inner_add_right,real_inner_smul_right,hz,he,mul_one,zero_add]
  have hcent (i : Fin 2) : BrightnessScaledTwoTap.centered (x i) = z := by
    change z + t i • e - ⟪e,z+t i • e⟫ • e = z
    rw [inner_add_right,real_inner_smul_right,hz,he,mul_one,zero_add,add_sub_cancel_right]
  have hbright (i : Fin 2) : BrightnessScaledTwoTap.brightness (x i) = Real.sqrt 2*t i :=
    congrArg (Real.sqrt 2 * ·) (hdc i)
  have hc (i : Fin 2) : BrightnessScaledTwoTap.contrast (x i) = Real.sqrt 2 • z := by
    rw [BrightnessScaledTwoTap.contrast,hcent,hshift,sub_neg_eq_add,← two_smul ℝ z,smul_smul]
    congr 1
    field_simp
    exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm
  have hs (i : Fin 2) : BrightnessScaledTwoTap.smooth (x i) = 0 := by
    simp only [BrightnessScaledTwoTap.smooth,hcent,hshift,add_neg_cancel,smul_zero]
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₂pos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have h₂ge : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hb₀ := zero_lt_one.trans_le hb
  have hD (i : Fin 2) : |t i| ≤ b := by fin_cases i <;> simp [t,abs_of_pos hb₀,hb]
  have hb1 : 0 < 1+b := by positivity
  have hy : BrightnessScaledTwoTap.Geometry (X.joint 0 1) X.x := by
    change (∀ i : Fin 2, |BrightnessScaledTwoTap.brightness (x i)| ≤ 2*(1+b) ∧
      ‖BrightnessScaledTwoTap.contrast (x i)‖+‖BrightnessScaledTwoTap.smooth (x i)‖ ≤ 4) ∧
      _ ∧ _ ∧ ∃ u : Features 2, ‖u‖ = 1 ∧ ∀ i : Fin 2, 1 ≤ ⟪u,BrightnessScaledTwoTap.contrast (x i)⟫
    refine ⟨fun i => ⟨?_,?_⟩,?_,?_,?_⟩
    · rw [hbright,abs_mul,abs_of_pos h₂pos]
      exact (mul_le_mul h₂le (hD i) (abs_nonneg _) zero_le_two).trans (by linarith)
    · rw [hc,hs,norm_zero,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos h₂pos,hnorm]
      nlinarith
    · change (2:ℝ)*(1/4) ≤ ∑ i : Fin 2, max (BrightnessScaledTwoTap.brightness (x i)) 0
      simp only [Fin.sum_univ_two,hbright]
      change (2:ℝ)*(1/4) ≤ max (Real.sqrt 2*1) 0 + max (Real.sqrt 2*(-b)) 0
      linarith [le_max_left (Real.sqrt 2*1) 0,le_max_right (Real.sqrt 2*(-b)) 0]
    · change (2:ℝ)*(1/4) ≤ ∑ i : Fin 2, max (-BrightnessScaledTwoTap.brightness (x i)) 0
      simp only [Fin.sum_univ_two,hbright]
      change (2:ℝ)*(1/4) ≤ max (-(Real.sqrt 2*1)) 0 + max (-(Real.sqrt 2*(-b))) 0
      nlinarith only [le_max_right (-(Real.sqrt 2*1)) 0,le_max_left (-(Real.sqrt 2*(-b))) 0,
        one_le_mul_of_one_le_of_one_le h₂ge hb]
    · refine ⟨(Real.sqrt 2)⁻¹ • z,?_,fun i => ?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₂pos),hnorm,inv_mul_cancel₀ h₂pos.ne']
      · rw [hc,real_inner_smul_left,real_inner_smul_right,hzz]
        field_simp
        linarith
  refine ⟨X,⟨hy,by norm_num [X],by norm_num [X],by dsimp [X]; positivity,by norm_num [X],
    by norm_num [X],by norm_num [X],?_,?_,?_,?_,?_,?_⟩,rfl,hdc 0,hdc 1⟩
  · change ∀ i : Fin 2, X.dc i ≠ 0 → 1 ≤ |X.dc i|
    intro i _
    rw [hdc]
    fin_cases i <;> simp [t,abs_of_pos hb₀,hb]
  · change ∀ i : Fin 2, ‖BrightnessScaledTwoTap.centered (x i)‖ ≤ 2
    intro i
    rwa [hcent,hnorm]
  · change 0 < X.dc (0:Fin 2)
    rw [hdc]
    norm_num [t]
  · change X.dc (1:Fin 2) < 0
    rw [hdc]
    simpa [t] using hb₀
  · change 0 ≤ b/(1+b) ∧ b/(1+b) ≤ 1
    exact ⟨by positivity,(div_le_one hb1).mpr (by linarith)⟩
  · change b/(1+b)*X.dc (0:Fin 2)+(1-b/(1+b))*X.dc (1:Fin 2) = 0
    simp only [hdc]
    change b/(1+b)*1+(1-b/(1+b))*(-b) = 0
    field_simp
    ring

end LongTails.Proofs.BrightnessContinuousCohorts
