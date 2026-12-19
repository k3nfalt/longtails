import LongTails.Proofs.BarrierSaddleInstance
import LongTails.Proofs.FiniteSumNondualLowerBound
import LongTails.TemplateLowerBound

namespace LongTails.Proofs.BarrierSaddleHardness

open LongTails.Setups.PointwiseSaddle
open BarrierSaddleTuning BarrierSaddleSimulation BarrierSaddleInstance BarrierSaddleCounting
open FiniteSumNondualLowerAveraging FiniteSumNondualLowerBound
open OracleTemplate MeasureTheory Classical
open scoped RealInnerProductSpace

variable {p : Params} {m : ℕ}

lemma average {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Fintype ι] (P : ProbabilityMeasure Ω)
    (hp : positive p) (hc : 0 < Fintype.card ι)
    (f : ι → Point p → ℝ) (out : ι → Ω → Point p)
    (bad : Ω → ι → Prop)
    (hbad : ∀ ω, 4 * (∑ i, if bad ω i then (1 : ℝ) else 0) ≤ Fintype.card ι)
    (hl : ∀ ω i, ¬ bad ω i → ∀ z : ℝ, 0 ≤ z →
      (∀ u, -z * ‖u‖ ^ 2 ≤ ⟪u, fderiv ℝ (gradient (f i)) (out i ω) u⟫) →
      16 * p.ε * p.δ ≤ p.δ * ‖gradient (f i) (out i ω)‖ + p.ε * z) :
    ∃ i, ¬ spec.successful p (f i) (out i) P := by
  by_contra h
  push Not at h
  choose κ hk using fun i => (h i).2.2.2
  let : IsProbabilityMeasure (P : Measure Ω) := P.prop
  let loss := fun i ω => p.δ * ‖gradient (f i) (out i ω)‖ + p.ε * κ i ω
  have hi (i : ι) : Integrable (loss i) (P : Measure Ω) :=
    ((h i).2.1.const_mul _).add ((hk i).1.const_mul _)
  have he := hp.2.2.2.2.1
  have hd := hp.2.2.2.2.2
  have hu (i : ι) : (∫ ω, loss i ω ∂(P : Measure Ω)) ≤ 2 * p.ε * p.δ := by
    unfold loss
    rw [integral_add ((h i).2.1.const_mul _) ((hk i).1.const_mul _),
      integral_const_mul, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (h i).2.2.1 hd.le,
      mul_le_mul_of_nonneg_left (hk i).2.1 he.le]
  have hlo (ω : Ω) : 12 * p.ε * p.δ * Fintype.card ι ≤ ∑ i, loss i ω := by
    have ht (i : ι) : 16 * p.ε * p.δ * (1 - if bad ω i then 1 else 0) ≤ loss i ω := by
      by_cases hb : bad ω i
      · simp only [hb,ite_true,sub_self,mul_zero,loss]
        exact add_nonneg (mul_nonneg hd.le (norm_nonneg _)) (mul_nonneg he.le ((hk i).2.2 ω).1)
      · simp only [hb,ite_false,sub_zero,mul_one]
        exact hl ω i hb _ ((hk i).2.2 ω).1 ((hk i).2.2 ω).2
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hh
    linarith [mul_le_mul_of_nonneg_left (hbad ω) (mul_pos he hd).le]
  have hint := integral_mono (integrable_const _) (integrable_finsetSum Finset.univ
    (fun i _ => hi i)) hlo
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ (fun i _ => hi i)] at hint
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hu i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  linarith [show 0 < p.ε * p.δ * Fintype.card ι by positivity]

lemma failure (hp : spec.valid p) (A : Alg p.d) (T : ℕ)
    (hb : (T : ℝ) * 2 ^ 190 ≤ PointwiseSaddleBudget.curvatureCost p)
    (P : ProbabilityMeasure (A.Seed × (ℕ → Unit))) :
    ∃ π : Fin (T + 1 + 1) ↪ Fin p.d,
      ¬ spec.successful p (hard p π) (fun ω : A.Seed × (ℕ → Unit) =>
        execute (replies p π) A (fun _ => T) ω.1 ω.2) P := by
  let I := CoordinateWords p.d (T + 1)
  let f := fun w : I => hard p (coordinateEmbedding w)
  let out := fun (w : I) (ω : A.Seed × (ℕ → Unit)) =>
    execute (replies p (coordinateEmbedding w)) A (fun _ => T) ω.1 ω.2
  let bad := fun (ω : A.Seed × (ℕ → Unit)) (w : I) =>
    exposed (amp p) (freq p) (wall p (T + 1)) A ω.1 T (coordinateEmbedding w)
  obtain ⟨hd,hs⟩ := dimension_cost hp hb
  have hdim : T + 1 + 1 ≤ p.d := by
    have h : ((T + 1 + 1 : ℕ) : ℝ) ≤ p.d := by linarith [dim_pos hp]
    exact_mod_cast h
  have hc : 0 < Fintype.card I := coordinateWords_card_pos p.d (T + 1) hdim
  have hr := wall_pos hp.1 (T + 1)
  have hbad (ω : A.Seed × (ℕ → Unit)) :
      4 * (∑ w : I, if bad ω w then (1 : ℝ) else 0) ≤ Fintype.card I :=
    few_exposed _ _ _ A ω.1 T hr (by omega : T < T + 1) (p.d / 2)
      (by linarith [dim_pos hp]) hd hs
  obtain ⟨w,hw⟩ := average P hp.1 hc f out bad hbad (fun ω w hn =>
    violation hp.1 _ _ (final_hidden _ _ _ A ω.1 hr T (by omega : T < T + 1)
      (coordinateEmbedding w) (unseen _ _ _ A ω.1 _ _ hn) ω.2))
  exact ⟨coordinateEmbedding w, hw⟩

lemma curvature (hp : spec.valid p) (A : Alg p.d) (b : Fin 1 → ℕ) (ht : 0 < b 0)
    (hb : (b 0 : ℝ) * 2 ^ 190 ≤ PointwiseSaddleBudget.curvatureCost p) :
    ∃ (f : Point p → ℝ) (O : Oracle (Point p) (Reply p)), spec.admissible p f O ∧
      ¬ spec.successful p f (fun ω : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b ω.1 ω.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ => ())), inferInstance⟩
  obtain ⟨π,h⟩ := failure hp A (b 0) hb P
  refine ⟨hard p π, replies p π, admissible hp.1 ht hb π, ?_⟩
  have he : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim _ _)
  exact fun hs => h (by
    change spec.successful p _ (fun ω : A.Seed × (ℕ → Unit) =>
      execute (replies p π) A b ω.1 ω.2) P at hs
    exact (congrArg (fun c => spec.successful p (hard p π) (fun ω : A.Seed × (ℕ → Unit) =>
      execute (replies p π) A c ω.1 ω.2) P) he).mp hs)

end LongTails.Proofs.BarrierSaddleHardness
