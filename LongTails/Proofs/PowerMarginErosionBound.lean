import LongTails.Proofs.PowerMarginErosionGate

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

lemma many_hits [Fintype ι] {L α m : ℝ} (hL : 1 ≤ L) (hn : Fintype.card ι ≤ exp L)
    (hα : α ∈ Set.Icc (exp (-L)) ((2:ℝ)^(-24:ℤ)))
    {U : Set E} (hU : MeasurableSet U) {a : ι → E} {b : ι → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hh : ∀ x ∈ U, Hits L α m 0 a b x) :
    (stdGaussian E).real U ≤
      exp (2^30*((finrank ℝ E:ℝ)+1)*L*α-m/(2^20*L^2)) := by
  classical
  let D := (finrank ℝ E:ℝ)
  let n := ⌈4*(L+5)*(D+1)⌉₊
  let p := 1/(2^20*L^2)
  let h := α/(D+1)
  let R : Field ι E := ⟨a,b,fun i => b i+4*α*‖a i‖,univ,U⟩
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hl : 0 < L := by linarith
  have h₁ := (exp_pos _).trans_le hα.1
  have h₂ : α ≤ 1/32 := hα.2.trans (by norm_num)
  have hd : h*(D+1) = α := div_mul_cancel₀ _ (by positivity)
  have h₃ : h ∈ Set.Icc (0:ℝ) (1/32) :=
    ⟨div_nonneg h₁.le (by positivity),by nlinarith [show 0 ≤ h by unfold h; positivity]⟩
  have hp : p ∈ Set.Icc (0:ℝ) (1/16) := by
    unfold p
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩
  have hu : 1/L ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,div_le_one_of_le₀ hL hl.le⟩
  have hm : 8008*L*p ≤ (1/L)/64 := by
    unfold p
    field_simp
    norm_num
  have hz : 4*α*(L+5) ≤ 0+(n:ℝ)*h := by
    have he : 4*(L+5)*(D+1) ≤ n := Nat.le_ceil _
    linarith only [mul_le_mul_of_nonneg_right he h₃.1,
      congrArg (fun t : ℝ => 4*(L+5)*t) hd]
  have hr : R.Valid L α m 0 0 :=
    ⟨hU,ha,hh,fun i _ => Ceiling.start h₁.le (ha i)⟩
  have h₄ := hr.recur hL hn le_rfl hα hp hu (by field_simp) hm h₃
    (show h*D ≤ α by linarith [h₃.1]) n (Fintype.card ι) (by simp) hz
  have he : R.g α p = U.indicator (1 : E → ℝ) := by
    have h₅ (x) : R.beyond α x = R.flags x := rfl
    simp only [Field.g,h₅,sub_self,mul_zero,exp_zero]
    rfl
  unfold Field.Price at h₄
  rw [he,integral_indicator_one hU] at h₄
  have hf := R.light_f hp.1
  have h₅ : (∫ x, R.f p x ∂stdGaussian E) ≤ 1 := by
    have hj := integral_mono (μ:=stdGaussian E) hf.integrable (integrable_const (1:ℝ))
      (fun x => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp.1) (Nat.cast_nonneg _)))
    simpa using hj
  refine h₄.trans ((mul_le_of_le_one_right (exp_pos _).le
    (rpow_le_one (integral_nonneg (f:=R.f p) hf.pos) h₅ (sub_nonneg.mpr hu.2))).trans
      (exp_le_exp.mpr ?_))
  have h₆ : (n:ℝ) ≤ 64*(D+1)*L := by
    have he : (n:ℝ) < 4*(L+5)*(D+1)+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [he,mul_le_mul_of_nonneg_right hL (show 0 ≤ D+1 by positivity),hD]
  have h₇ : R.bill m 0 (1/L) p = -(m/(2^20*L^2)) := by
    simp only [Field.bill,R,p,card_univ]
    ring
  rw [h₇]
  change _ ≤ 2^30*(D+1)*L*α-_
  linarith only [mul_le_mul_of_nonneg_right h₆ h₁.le]

end LongTails.Proofs.PowerMarginErosion
