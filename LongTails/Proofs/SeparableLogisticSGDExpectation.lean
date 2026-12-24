import LongTails.Proofs.SeparableLogisticSGDLastIterate
import LongTails.Proofs.AdaptiveOracleConcentration
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDExpectation

open LongTails.Proofs.SeparableLogisticSGDSlowDrift
open LongTails.Proofs.SeparableLogisticSGDLastIterate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]

def pre (J : ℕ → Ω → Fin n) (m : ℕ) (ω : Ω) : Fin m → Fin n := fun i => J i ω

omit [NeZero n] in
lemma measurable_pre (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s)) (m : ℕ) :
    Measurable (pre J m) :=
  Measurable.of_eval fun i => hJ i

omit [NeZero n] in
lemma integrable_fintype {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : Ω → A) (hX : Measurable X) (f : A → ℝ) : Integrable (fun ω => f (X ω)) P := by
  have hf : Measurable f := measurable_of_countable f
  refine Integrable.of_bound (C := ∑ q, |f q|) (hf.comp hX).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun q => |f q|) (fun q _ => abs_nonneg _) (Finset.mem_univ _)

lemma avg_step (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s)) (hind : iIndepFun J P)
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure) (m : ℕ)
    (g : (Fin m → Fin n) → Fin n → ℝ) :
    ∫ ω, g (pre J m ω) (J m ω) ∂P = ∫ ω, (∑ i, g (pre J m ω) i) / (n : ℝ) ∂P := by
  have hH := measurable_pre J hJ m
  have hind' : IndepFun (pre J m) (J m) P :=
    LongTails.Proofs.AdaptiveOracleConcentration.iid_history_independent hJ hind m
  have heq : P.map (fun ω => (pre J m ω, J m ω)) =
      (P.map (pre J m)).prod (PMF.uniformOfFintype (Fin n)).toMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable (hJ m).aemeasurable).1 hind',
      hlaw]
  let f : (Fin m → Fin n) × Fin n → ℝ := fun x => g x.1 x.2
  have hf : Measurable f := measurable_of_countable f
  have hpm : IsProbabilityMeasure (P.map (pre J m)) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  have hunif : ∀ a : Fin m → Fin n,
      ∫ i, f (a, i) ∂(PMF.uniformOfFintype (Fin n)).toMeasure = (∑ i, g a i) / (n : ℝ) := by
    intro a
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, f, smul_eq_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    ring
  calc ∫ ω, g (pre J m ω) (J m ω) ∂P
      = ∫ x, f x ∂(P.map (fun ω => (pre J m ω, J m ω))) :=
        (integral_map (hH.prodMk (hJ m)).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂((P.map (pre J m)).prod (PMF.uniformOfFintype (Fin n)).toMeasure) := by
        rw [heq]
    _ = ∫ a, ∫ i, f (a, i) ∂(PMF.uniformOfFintype (Fin n)).toMeasure ∂(P.map (pre J m)) :=
        integral_prod _ Integrable.of_finite
    _ = ∫ a, (∑ i, g a i) / (n : ℝ) ∂(P.map (pre J m)) := by simp only [hunif]
    _ = ∫ ω, (∑ i, g (pre J m ω) i) / (n : ℝ) ∂P :=
        integral_map hH.aemeasurable (measurable_of_countable _).aestronglyMeasurable

section Vector

variable {d : ℕ} (η : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))

def extend (m : ℕ) (q : Fin m → Fin n) : ℕ → Fin n :=
  fun s => if h : s < m then q ⟨s, h⟩ else 0

noncomputable def prefixIterate (m : ℕ) (q : Fin m → Fin n) : EuclideanSpace ℝ (Fin d) :=
  iterate η z (extend m q) m

noncomputable def avgLoss (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i, Real.log (1 + Real.exp (-⟪w, z i⟫))) / (n : ℝ)

omit [NeZero n] in
lemma iterate_congr {idx idx' : ℕ → Fin n} (t : ℕ) (h : ∀ s < t, idx s = idx' s) :
    iterate η z idx t = iterate η z idx' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iterate]
    rw [ih fun s hs => h s (by omega), h t (by omega)]

omit [MeasurableSpace Ω] in
lemma iterate_eq_prefix (J : ℕ → Ω → Fin n) (ω : Ω) (m : ℕ) :
    iterate η z (fun s => J s ω) m = prefixIterate η z m (pre J m ω) :=
  iterate_congr η z m fun s hs => by simp [extend, pre, hs]

omit [NeZero n] in
lemma avgLoss_nonneg (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ avgLoss z w := by
  unfold avgLoss
  refine div_nonneg (Finset.sum_nonneg fun i _ => Real.log_nonneg ?_) (Nat.cast_nonneg _)
  linarith [Real.exp_pos (-⟪w, z i⟫)]

variable {η z}

lemma expected_step {R : ℝ} (hη : 0 ≤ η) (hz : ∀ i, ‖z i‖ ≤ R) (J : ℕ → Ω → Fin n)
    (hJ : ∀ s, Measurable (J s)) (hind : iIndepFun J P)
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure) (m : ℕ)
    (V : (Fin m → Fin n) → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖iterate η z (fun s => J s ω) (m + 1) - V (pre J m ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖iterate η z (fun s => J s ω) m - V (pre J m ω)‖ ^ 2 ∂P
        - 2 * η * (∫ ω, avgLoss z (iterate η z (fun s => J s ω) m) ∂P
          - ∫ ω, avgLoss z (V (pre J m ω)) ∂P)
        + η ^ 2 * R ^ 2 * ∫ ω, avgLoss z (iterate η z (fun s => J s ω) m) ∂P := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  let W := prefixIterate η z m
  let g : (Fin m → Fin n) → Fin n → ℝ := fun q i =>
    ‖W q - V q‖ ^ 2 - 2 * η * (Real.log (1 + Real.exp (-⟪W q, z i⟫)) -
      Real.log (1 + Real.exp (-⟪V q, z i⟫))) + η ^ 2 * R ^ 2 * Real.log (1 + Real.exp (-⟪W q, z i⟫))
  have hpt : ∀ ω, ‖iterate η z (fun s => J s ω) (m + 1) - V (pre J m ω)‖ ^ 2 ≤
      g (pre J m ω) (J m ω) := by
    intro ω
    have h := step_inequality (W (pre J m ω)) (V (pre J m ω)) (z (J m ω)) hη (hz (J m ω))
    have he : iterate η z (fun s => J s ω) (m + 1) =
        W (pre J m ω) + (η * Real.sigmoid (-⟪W (pre J m ω), z (J m ω)⟫)) • z (J m ω) := by
      simp only [iterate, W, ← iterate_eq_prefix]
    rw [he]; exact h
  have hpair : Measurable fun ω => (pre J m ω, J m ω) := (measurable_pre J hJ m).prodMk (hJ m)
  have hi1 : Integrable (fun ω => ‖iterate η z (fun s => J s ω) (m + 1) - V (pre J m ω)‖ ^ 2) P := by
    have he : (fun ω => ‖iterate η z (fun s => J s ω) (m + 1) - V (pre J m ω)‖ ^ 2) =
        fun ω => (fun x : (Fin m → Fin n) × Fin n =>
          ‖W x.1 + (η * Real.sigmoid (-⟪W x.1, z x.2⟫)) • z x.2 - V x.1‖ ^ 2)
          (pre J m ω, J m ω) := by
      funext ω
      simp only [iterate, W, ← iterate_eq_prefix]
    rw [he]
    exact integrable_fintype (P := P) _ hpair (fun x : (Fin m → Fin n) × Fin n =>
      ‖W x.1 + (η * Real.sigmoid (-⟪W x.1, z x.2⟫)) • z x.2 - V x.1‖ ^ 2)
  have hi2 : Integrable (fun ω => g (pre J m ω) (J m ω)) P :=
    integrable_fintype (P := P) (fun ω => (pre J m ω, J m ω)) hpair (fun x => g x.1 x.2)
  have havg : ∀ q, (∑ i, g q i) / (n : ℝ) =
      ‖W q - V q‖ ^ 2 - 2 * η * (avgLoss z (W q) - avgLoss z (V q)) +
        η ^ 2 * R ^ 2 * avgLoss z (W q) := by
    intro q
    simp only [g, avgLoss, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmp := measurable_pre J hJ m
  have hA : Integrable (fun ω => ‖W (pre J m ω) - V (pre J m ω)‖ ^ 2) P :=
    integrable_fintype (P := P) _ hmp (fun q => ‖W q - V q‖ ^ 2)
  have hB : Integrable (fun ω => avgLoss z (W (pre J m ω))) P :=
    integrable_fintype (P := P) _ hmp (fun q => avgLoss z (W q))
  have hC : Integrable (fun ω => avgLoss z (V (pre J m ω))) P :=
    integrable_fintype (P := P) _ hmp (fun q => avgLoss z (V q))
  have hw : ∀ ω, iterate η z (fun s => J s ω) m = W (pre J m ω) := fun ω =>
    iterate_eq_prefix η z J ω m
  simp only [hw]
  calc ∫ ω, ‖iterate η z (fun s => J s ω) (m + 1) - V (pre J m ω)‖ ^ 2 ∂P
      ≤ ∫ ω, g (pre J m ω) (J m ω) ∂P := integral_mono hi1 hi2 hpt
    _ = ∫ ω, (∑ i, g (pre J m ω) i) / (n : ℝ) ∂P := avg_step J hJ hind hlaw m g
    _ = ∫ ω, (‖W (pre J m ω) - V (pre J m ω)‖ ^ 2 -
          2 * η * (avgLoss z (W (pre J m ω)) - avgLoss z (V (pre J m ω))) +
          η ^ 2 * R ^ 2 * avgLoss z (W (pre J m ω))) ∂P := by simp only [havg]
    _ = _ := by
        have hBC : Integrable (fun ω => 2 * η * (avgLoss z (W (pre J m ω)) -
            avgLoss z (V (pre J m ω)))) P := (hB.sub hC).const_mul _
        have e1 := integral_add (μ := P) (f := fun ω => ‖W (pre J m ω) - V (pre J m ω)‖ ^ 2 -
            2 * η * (avgLoss z (W (pre J m ω)) - avgLoss z (V (pre J m ω))))
          (g := fun ω => η ^ 2 * R ^ 2 * avgLoss z (W (pre J m ω))) (hA.sub hBC) (hB.const_mul _)
        have e2 := integral_sub (μ := P) (f := fun ω => ‖W (pre J m ω) - V (pre J m ω)‖ ^ 2)
          (g := fun ω => 2 * η * (avgLoss z (W (pre J m ω)) - avgLoss z (V (pre J m ω)))) hA hBC
        have e3 := integral_sub (μ := P) (f := fun ω => avgLoss z (W (pre J m ω)))
          (g := fun ω => avgLoss z (V (pre J m ω))) hB hC
        rw [e1, e2, integral_const_mul, integral_const_mul, e3]

lemma telescope {R : ℝ} (hη : 0 ≤ η) (hz : ∀ i, ‖z i‖ ≤ R) (J : ℕ → Ω → Fin n)
    (hJ : ∀ s, Measurable (J s)) (hind : iIndepFun J P)
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure) (S : ℕ)
    (V : (Fin S → Fin n) → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∫ ω, ‖iterate η z (fun s => J s ω) (S + m) - V (pre J S ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖iterate η z (fun s => J s ω) S - V (pre J S ω)‖ ^ 2 ∂P
        - ∑ t ∈ Finset.range m, ((2 * η - η ^ 2 * R ^ 2) *
            ∫ ω, avgLoss z (iterate η z (fun s => J s ω) (S + t)) ∂P
          - 2 * η * ∫ ω, avgLoss z (V (pre J S ω)) ∂P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := expected_step (P := P) hη hz J hJ hind hlaw (S + m)
      (fun q => V fun i => q (Fin.castLE (Nat.le_add_right S m) i))
    have hV : ∀ ω, (fun i : Fin S => pre J (S + m) ω (Fin.castLE (Nat.le_add_right S m) i)) =
        pre J S ω := fun ω => rfl
    simp only [hV] at h
    rw [Finset.sum_range_succ]
    rw [show S + (m + 1) = S + m + 1 from rfl]
    linarith

lemma sum_le_comparator {R : ℝ} (hη : 0 ≤ η) (hz : ∀ i, ‖z i‖ ≤ R) (J : ℕ → Ω → Fin n)
    (hJ : ∀ s, Measurable (J s)) (hind : iIndepFun J P)
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (2 * η - η ^ 2 * R ^ 2) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, avgLoss z (iterate η z (fun s => J s ω) t) ∂P ≤
      ‖u‖ ^ 2 + 2 * η * ((T : ℝ) + 1) * avgLoss z u := by
  have h := telescope (P := P) hη hz J hJ hind hlaw 0 (fun _ => u) (T + 1)
  have h0 : 0 ≤ ∫ ω, ‖iterate η z (fun s => J s ω) (0 + (T + 1)) - u‖ ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  simp only [zero_add, iterate, zero_sub, norm_neg, integral_const, probReal_univ, one_smul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h h0
  push_cast at h
  linarith

lemma suffix_le {R : ℝ} (hη : 0 ≤ η) (hz : ∀ i, ‖z i‖ ≤ R) (J : ℕ → Ω → Fin n)
    (hJ : ∀ s, Measurable (J s)) (hind : iIndepFun J P)
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure) (S m : ℕ) :
    (2 * η - η ^ 2 * R ^ 2) * ∑ t ∈ Finset.range m,
        ∫ ω, avgLoss z (iterate η z (fun s => J s ω) (S + t)) ∂P ≤
      2 * η * (m : ℝ) * ∫ ω, avgLoss z (iterate η z (fun s => J s ω) S) ∂P := by
  have h := telescope (P := P) hη hz J hJ hind hlaw S (prefixIterate η z S) m
  have h0 : 0 ≤ ∫ ω, ‖iterate η z (fun s => J s ω) (S + m) -
      prefixIterate η z S (pre J S ω)‖ ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  simp only [← iterate_eq_prefix, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h h0
  linarith

lemma last_iterate_bound {R : ℝ} (hη : 0 < η) (hηR : η * R ^ 2 < 2) (hz : ∀ i, ‖z i‖ ≤ R)
    (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s)) (hind : iIndepFun J P)
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, avgLoss z (iterate η z (fun s => J s ω) T) ∂P ≤
      Real.exp (η * R ^ 2 / 2 * harm T) *
        ((‖u‖ ^ 2 + 2 * η * ((T : ℝ) + 1) * avgLoss z u) /
          ((2 * η - η ^ 2 * R ^ 2) * ((T : ℝ) + 1))) := by
  set a : ℕ → ℝ := fun t => ∫ ω, avgLoss z (iterate η z (fun s => J s ω) t) ∂P with ha_def
  have ha : ∀ t, 0 ≤ a t := fun t => integral_nonneg fun ω => avgLoss_nonneg z _
  have hden : 0 < 2 * η - η ^ 2 * R ^ 2 := by nlinarith
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hsuf : ∀ k < T, (1 - η * R ^ 2 / 2) * ∑ t ∈ Finset.Icc (T - (k + 1)) T, a t ≤
      ((k : ℝ) + 2) * a (T - (k + 1)) := by
    intro k hk
    have h := suffix_le (P := P) hη.le hz J hJ hind hlaw (T - (k + 1)) (k + 2)
    have hre : ∑ t ∈ Finset.Icc (T - (k + 1)) T, a t =
        ∑ t ∈ Finset.range (k + 2), a (T - (k + 1) + t) := by
      have hIcc : Finset.Icc (T - (k + 1)) T = Finset.Ico (T - (k + 1)) (T + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      congr 2
      omega
    rw [hre]
    push_cast at h
    have h2 : 2 * η * ((1 - η * R ^ 2 / 2) * ∑ t ∈ Finset.range (k + 2), a (T - (k + 1) + t)) ≤
        2 * η * (((k : ℝ) + 2) * a (T - (k + 1))) := by
      have : 2 * η * ((1 - η * R ^ 2 / 2) * ∑ t ∈ Finset.range (k + 2), a (T - (k + 1) + t)) =
          (2 * η - η ^ 2 * R ^ 2) * ∑ t ∈ Finset.range (k + 2), a (T - (k + 1) + t) := by ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hlast := last_le_average a ha (c := η * R ^ 2 / 2) T hsuf T le_rfl
  have hsum := sum_le_comparator (P := P) hη.le hz J hJ hind hlaw u T
  have hIcc : ∑ t ∈ Finset.Icc (T - T) T, a t = ∑ t ∈ Finset.range (T + 1), a t := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc] at hlast
  have hS : ∑ t ∈ Finset.range (T + 1), a t ≤
      (‖u‖ ^ 2 + 2 * η * ((T : ℝ) + 1) * avgLoss z u) / (2 * η - η ^ 2 * R ^ 2) := by
    rw [le_div_iff₀ hden]; linarith
  have hE : 0 < Real.exp (η * R ^ 2 / 2 * harm T) := Real.exp_pos _
  calc a T ≤ Real.exp (η * R ^ 2 / 2 * harm T) * (∑ t ∈ Finset.range (T + 1), a t) /
        ((T : ℝ) + 1) := hlast
    _ = Real.exp (η * R ^ 2 / 2 * harm T) * ((∑ t ∈ Finset.range (T + 1), a t) /
        ((T : ℝ) + 1)) := by ring
    _ ≤ Real.exp (η * R ^ 2 / 2 * harm T) *
        (((‖u‖ ^ 2 + 2 * η * ((T : ℝ) + 1) * avgLoss z u) / (2 * η - η ^ 2 * R ^ 2)) /
          ((T : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS hT1.le) hE.le
    _ = _ := by rw [div_div]

end Vector

end LongTails.Proofs.SeparableLogisticSGDExpectation
