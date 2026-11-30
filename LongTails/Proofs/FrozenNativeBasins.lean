import LongTails.Proofs.BrightnessNativeInitialization
import LongTails.Proofs.FrozenAxialFeasibility
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace LongTails.Proofs.FrozenNativeBasins

open LongTails.Setups
open BrightnessFrozenReadout
open ManySampleConvolutionalPerceptron (Space)
open TwoSampleQuadraticPerceptron (Features shift)
open BrightnessScaledTwoTap (contrast)
open FrozenAxialFeasibility

lemma linear_nonzero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) {x : E} (hx : f x ≠ 0) : ∀ᵐ y ∂volume, f y ≠ 0 := by
  have hk : LinearMap.ker f ≠ ⊤ := fun h => hx <|
    (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f by rw [h]; trivial))
  exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ hk)

noncomputable def combination {d : ℕ} (z v : Features d) : (ℝ × ℝ) →ₗ[ℝ] Features d where
  toFun a := a.1 • z + a.2 • v
  map_add' _ _ := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' _ _ := by simp [smul_add,smul_smul]

lemma bilinear_nonzero {d : ℕ} (z v : Features d) (hz : z ≠ 0) :
    ∀ᵐ s : Space d ∂volume, s.1.1 * ⟪z,s.2⟫ + s.1.2 * ⟪v,s.2⟫ ≠ 0 := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h : combination z v ((1,0) : ℝ × ℝ) ≠ 0 := by simpa [combination] using hz
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ((isOpen_ne_fun (by fun_prop) continuous_const).measurableSet)).mpr
  filter_upwards [linear_nonzero _ h] with a ha
  have hn : innerSL ℝ (combination z v a) (combination z v a) ≠ 0 := by
    simpa only [innerSL_apply_apply,ne_eq,inner_self_eq_zero] using ha
  filter_upwards [linear_nonzero (innerSL ℝ (combination z v a)).toLinearMap hn] with w hw
  simpa only [ContinuousLinearMap.coe_coe,innerSL_apply_apply,combination,LinearMap.coe_mk,
    AddHom.coe_mk,inner_add_left,real_inner_smul_left] using hw

lemma spatial_nonzero (X : Cohort) (hX : X.Regular) (i j : Fin X.n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    ∀ᵐ s : Space X.d ∂volume, a*X.detailScore s i + b*X.detailScore s j ≠ 0 := by
  let z := a • X.z i + b • X.z j
  let v := a • shift (X.z i) + b • shift (X.z j)
  obtain ⟨u,_,hsep⟩ := hX.geometry.2.2.2
  have hpos (l : Fin X.n) : 0 < ⟪X.z l,u⟫ - ⟪shift (X.z l),u⟫ := by
    have hh := hX.margin.trans_le (hsep l)
    rw [real_inner_comm (contrast (X.x l)) u] at hh
    change 0 < ⟪(Real.sqrt 2)⁻¹ • (X.z l - shift (X.z l)),u⟫ at hh
    rw [real_inner_smul_left,inner_sub_left] at hh
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hh
  have hz : z ≠ 0 := by
    intro H
    have H' : v = 0 := by
      have ht := congrArg shift H
      simpa only [z,v,TwoSampleQuadraticPerceptronEmbedding.shift_add,
        TwoSampleQuadraticPerceptronEmbedding.shift_smul,show shift (0 : Features X.d) = 0 from rfl]
        using ht
    have U := congrArg (fun w => ⟪w,u⟫) H
    have V := congrArg (fun w => ⟪w,u⟫) H'
    simp only [z,v,inner_add_left,real_inner_smul_left,inner_zero_left] at U V
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith only [U,V,mul_pos (by linarith : 0 < b) (hpos j)]
    · nlinarith only [U,V,mul_pos ha' (hpos i),mul_nonneg hb (hpos j).le]
  filter_upwards [bilinear_nonzero z v hz] with s hs
  dsimp only [Cohort.detailScore]
  simp only [z,v,inner_add_left,real_inner_smul_left] at hs
  intro h
  apply hs
  linarith

lemma ae_dichotomy (X : Cohort) (hX : X.Regular) :
    ∀ᵐ s : Space X.d ∂volume, Repairable X.dc (X.detailScore s) ∨ Deficit X.dc (X.detailScore s) := by
  have hz (i : Fin X.n) : ∀ᵐ s : Space X.d ∂volume, X.detailScore s i ≠ 0 := by
    simpa using spatial_nonzero X hX i i (a := 1) (b := 0) zero_le_one le_rfl (by norm_num)
  have hpair (i j : Fin X.n) : ∀ᵐ s : Space X.d ∂volume,
      0 < X.dc i → X.dc j < 0 → (-X.dc j)*X.detailScore s i+X.dc i*X.detailScore s j ≠ 0 := by
    by_cases hi : 0 < X.dc i <;> by_cases hj : X.dc j < 0
    · filter_upwards [spatial_nonzero X hX i j (neg_nonneg.mpr hj.le) hi.le (by linarith)] with s hs
      exact fun _ _ => hs
    all_goals simp_all
  filter_upwards [Filter.eventually_all.mpr hz,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hpair i))] with s hs hp
  exact dichotomy ⟨X.i,hX.pos⟩ ⟨X.j,hX.neg⟩ (fun i _ => hs i) hp

end LongTails.Proofs.FrozenNativeBasins
