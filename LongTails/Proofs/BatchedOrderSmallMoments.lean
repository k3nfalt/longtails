import LongTails.Proofs.BatchedOrderTruncation
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Finset

namespace LongTails.Proofs.BatchedOrderSmallMoments

open BatchedOrderTruncation

lemma real_union_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  have h := measure_biUnion_finset_le (μ := P) s E
  simpa [measureReal_def, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] using
    ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)) h

lemma low_moment_sign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hXi : ∀ i, Integrable (X i) P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hI : ∀ i, Integrable (fun ω => |X i ω| ^ q) P)
    (n : ℕ) (hc : ∑ i ∈ range n, (∫ ω, |X i ω| ^ q ∂P) ≤ 1 / 32) :
    P.real {ω | (∑ i ∈ range n, X i ω) ≤ -1} ≤ 1 / 4 := by
  let Y := fun i ω => trim (X i ω)
  let S := fun ω => ∑ i ∈ range n, Y i ω
  let E := fun i => {ω | 1 < |X i ω|}
  let T := ⋃ i ∈ range n, E i
  have hy i : MemLp (Y i) 2 P := trim_lp (hm i) 2
  have hsum : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hy i)
  have htail : P.real T ≤ 1/32 :=
    (real_union_bound _ _).trans ((sum_le_sum (fun i _ => tail_probability (hm i)
      (zero_le_one.trans hq1) (hI i))).trans hc)
  have hmean : |∫ ω, S ω ∂P| ≤ 1/32 := by
    rw [show (∫ ω, S ω ∂P) = ∑ i ∈ range n, ∫ ω, Y i ω ∂P from
      integral_finsetSum _ (fun i _ => (hy i).integrable (by norm_num))]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
      mean_trim (hm i) (hXi i) (h0 i) hq1 (hI i))).trans hc)
  have hvar : Var[S; P] ≤ 1/32 := by
    have hind := hi.comp (fun _ => trim) (fun _ => measurable_trim)
    have h := IndepFun.variance_sum (s := range n) (fun i _ => hy i)
      (fun _ _ _ _ hij => hind.indepFun hij)
    have he : S = ∑ i ∈ range n, Y i := by funext ω; simp [S]
    rw [he, h]
    exact (sum_le_sum (fun i _ => trimmed_variance (hm i) (zero_le_one.trans hq1) hq2 (hI i))).trans hc
  let F := {ω | 1 / 2 ≤ |S ω - ∫ w, S w ∂P|}
  have hF : P.real F ≤ 1/8 := by
    have h := meas_ge_le_variance_div_sq hsum (by norm_num : (0 : ℝ) < 1 / 2)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hh
    change P.real F ≤ _ at hh
    norm_num at hh
    linarith
  have hsub : {ω | (∑ i ∈ range n, X i ω) ≤ -1} ⊆ T ∪ F := by
    intro ω hω
    by_cases ht : ω ∈ T
    · exact Or.inl ht
    · right
      have hbound i (h : i ∈ range n) : |X i ω| ≤ 1 := by
        by_contra! hh
        exact ht (Set.mem_iUnion₂.mpr ⟨i, h, hh⟩)
      have he : S ω = ∑ i ∈ range n, X i ω :=
        sum_congr rfl (fun i h => by simp [Y, trim, hbound i h])
      change (∑ i ∈ range n, X i ω) ≤ -1 at hω
      change 1 / 2 ≤ |S ω - ∫ w, S w ∂P|
      have hm' := (abs_le.mp hmean).1
      linarith [neg_abs_le (S ω - ∫ w, S w ∂P)]
  have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  linarith

end LongTails.Proofs.BatchedOrderSmallMoments
