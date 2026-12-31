import LongTails.Proofs.PowerMarginErosionCap
import LongTails.Proofs.PowerMarginErosionThin

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

structure Field (ι E : Type) where
  a : ι → E
  b : ι → ℝ
  c : ι → ℝ
  I : Finset ι
  U : Set E

namespace Field

variable [Fintype ι] (R : Field ι E)

noncomputable def flags (x : E) := R.I.filter fun i => R.c i < ⟪R.a i,x⟫

noncomputable def beyond (α : ℝ) (x : E) :=
  univ.filter fun i => R.b i + 4*α*‖R.a i‖ < ⟪R.a i,x⟫

noncomputable def f (p : ℝ) (x : E) := exp (-p * (R.flags x).card)

noncomputable def g (α p : ℝ) : E → ℝ :=
  R.U.indicator fun x => exp (1000*p*((R.beyond α x).card - ((R.flags x).card : ℝ)))

structure Valid (L α m s z : ℝ) : Prop where
  meas : MeasurableSet R.U
  bound : ∀ i, ‖R.a i‖ ≤ 1
  hit : ∀ x ∈ R.U, Hits L α m s R.a R.b x
  ceil : ∀ i ∈ R.I, Ceiling α z ‖R.a i‖ (R.b i) (R.c i)

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma count_meas (J : Finset ι) (a : ι → E) (c : ι → ℝ) :
    Measurable (fun x => ((J.filter fun i => c i < ⟪a i,x⟫).card : ℝ)) := by
  classical
  have h (x : E) : ((J.filter fun i => c i < ⟪a i,x⟫).card : ℝ) =
      ∑ i ∈ J, if c i < ⟪a i,x⟫ then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [h]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma light_f {p : ℝ} (hp : 0 ≤ p) : Light (R.f p) := by
  refine ⟨?_,fun _ => (exp_pos _).le,1,fun x => exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by positivity))⟩
  exact Real.continuous_exp.measurable.comp ((count_meas R.I R.a R.c).const_mul (-p))

omit [FiniteDimensional ℝ E] in
lemma light_g {p : ℝ} (hp : 0 ≤ p) (α : ℝ) (hm : MeasurableSet R.U) : Light (R.g α p) := by
  refine ⟨?_,fun x => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) x,
    exp (1000*p*Fintype.card ι),fun x => ?_⟩
  · apply Measurable.indicator _ hm
    apply Real.continuous_exp.measurable.comp
    exact ((count_meas univ R.a (fun i => R.b i+4*α*‖R.a i‖)).sub
      (count_meas R.I R.a R.c)).const_mul _
  · unfold g
    by_cases hx : x ∈ R.U
    · rw [Set.indicator_of_mem hx,exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.mpr (card_le_univ _))
    rw [Set.indicator_of_notMem hx]
    exact (exp_pos _).le

omit [Fintype ι] in
lemma mass_f {p : ℝ} (hp : 0 ≤ p) :
    exp (-p * R.I.card) ≤ (∫ x, R.f p x ∂stdGaussian E) := by
  have h := integral_mono (μ:=stdGaussian E) (integrable_const (exp (-p * R.I.card)))
    (R.light_f hp).integrable (fun x => exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (card_filter_le _ _)) (neg_nonpos.mpr hp)))
  simpa using h

noncomputable def condition (α : ℝ) (v y : E) : Field ι E where
  a i := off v (R.a i)
  b i := R.b i - ⟪v,y⟫*⟪R.a i,v⟫
  c i := min (R.c i - ⟪v,y⟫*⟪R.a i,v⟫)
    (R.b i - ⟪v,y⟫*⟪R.a i,v⟫+4*α*‖off v (R.a i)‖)
  I := R.I
  U := (fun x => redraw v (x,y)) ⁻¹' R.U

variable {R} {L α m s z : ℝ}

lemma Valid.condition (h : R.Valid L α m s z) (hL : 1 ≤ L) (hα : 0 ≤ α)
    (hn : Fintype.card ι ≤ exp L) {v : E} (hv : ‖v‖ = 1) (y : E) :
    (R.condition α v y).Valid L α m (s+1) z where
  meas := h.meas.preimage (by unfold redraw; fun_prop)
  bound i := (off_le hv _).trans (h.bound i)
  hit x hx := Hits.change hv hL hn h.bound y (h.hit _ hx)
  ceil i hi := (h.ceil i hi).cap hα (off_le hv _) _

end Field

end LongTails.Proofs.PowerMarginErosion
