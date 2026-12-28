import LongTails.Proofs.MarkovOmissionMoments
import LongTails.Proofs.MarkovOmissionTranscript
import LongTails.Proofs.MarkovParityChain

open MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.MarkovOmission

open PolynomialMixingLowerBound OracleTemplate.MarkovProduct
open LongTails.Setups.HeavyTailedMarkovSmoothAndConvex

variable {Z : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace Z]
  [MeasurableSingletonClass Z] [DecidableEq Z] {H : ℕ} [NeZero H]

noncomputable def stream (Z : Type) [Fintype Z] [Nonempty Z] [MeasurableSpace Z]
    (H : ℕ) [NeZero H] (r : unitInterval) :=
  pathLaw (refreshKernel (uniform (Z × Fin H)) r) (uniform (Z × Fin H))

def jump (a b : Z × Fin H) : ℝ := if a.1 = b.1 then 0 else 1

variable (r : unitInterval)

lemma jump_bound (a : Z × Fin H) :
    ∫ b, jump a b ∂refreshKernel (uniform (Z × Fin H)) r a ≤ r := by
  let π := uniform (Z × Fin H)
  change ∫ b, jump a b ∂(_ + _ : Measure (Z × Fin H)) ≤ _
  rw [integral_add_measure (finite_integrable _ _) (finite_integrable _ _),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
  have hb : ∫ b, jump a b ∂(π : Measure (Z × Fin H)) ≤ 1 :=
    (integral_mono (finite_integrable _ _) (integrable_const (1:ℝ))
      (fun b => by change jump a b ≤ 1; unfold jump; split <;> norm_num)).trans_eq (by simp)
  simp only [show jump a a = 0 by simp [jump], smul_zero, zero_add]
  exact mul_le_of_le_one_right r.2.1 hb

lemma jump_time (t : ℕ) :
    ∫ ω, jump (ω t) (ω (t+1)) ∂(stream Z H r : Measure (ℕ → Z × Fin H)) ≤ r := by
  let π := uniform (Z × Fin H)
  let κ := refreshKernel π r
  let W := fun (h : Finset.Iic t → Z × Fin H) (y : Z × Fin H) =>
    jump (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) y
  have he := finite_pathLaw_integral_future κ π t 1 W
  change (∫ ω, jump (ω t) (ω (t+1)) ∂(pathLaw κ π : Measure (ℕ → Z × Fin H))) ≤ _
  rw [show (∫ ω, jump (ω t) (ω (t+1)) ∂(pathLaw κ π : Measure (ℕ → Z × Fin H))) = _ from he]
  refine (integral_mono (finite_integrable _ _) (integrable_const (r : ℝ))
    (fun h => ?_)).trans_eq (by simp)
  simpa only [pow_one, W, κ, π] using jump_bound r (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)

omit [DecidableEq Z] in
lemma correction_time (t : ℕ) :
    ∫ ω, (if (ω t).2 = 0 then (1 : ℝ) else 0)
        ∂(stream Z H r : Measure (ℕ → Z × Fin H)) = (H : ℝ)⁻¹ := by
  let π := uniform (Z × Fin H)
  let κ := refreshKernel π r
  let f := fun a : Z × Fin H => if a.2 = 0 then (1 : ℝ) else 0
  have he := OracleTemplate.HeavyTailedMarkovGradient.pathLaw_stationary_marginal κ π
    (refreshKernel_stationary π r) t
  have h := integral_map (μ := (pathLaw κ π : Measure (ℕ → Z × Fin H)))
    (measurable_pi_apply t).aemeasurable (measurable_of_countable f).aestronglyMeasurable
  rw [he] at h
  refine h.symm.trans ?_
  unfold π
  rw [uniform_eq, OracleTemplate.MixedNoise.integral_uniform_finite, Fintype.sum_prod_type]
  simp [f]

noncomputable def charge (K N : ℕ) (ω : ℕ → Z × Fin H) : ℝ :=
  ∑ t ∈ Finset.range N, (jump (ω t) (ω (t+1)) + if (ω t).2 = 0 then (K : ℝ) else 0)

omit [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
lemma charge_nn (K N : ℕ) (ω : ℕ → Z × Fin H) : 0 ≤ charge K N ω := by
  unfold charge jump
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

omit [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
lemma charge_enough (K N : ℕ) (ω : ℕ → Z × Fin H) (h : charge K N ω < K) :
    changes (fun t => (ω t).1) N < K ∧ ∀ t < N, (ω t).2 ≠ 0 := by
  have hc (m : ℕ) : (changes (fun t => (ω t).1) m : ℝ) ≤ charge K m ω := by
    induction m with
    | zero => simp [changes, charge]
    | succ m ih =>
      unfold charge at *
      rw [changes, Nat.cast_add, Finset.sum_range_succ]
      unfold jump at *
      split_ifs <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) K]
  constructor
  · exact_mod_cast (hc N).trans_lt h
  · intro t ht he
    apply not_le.mpr h
    unfold charge
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by unfold jump; split_ifs <;> positivity)
      (Finset.mem_range.mpr ht))
    rw [ite_eq_left he]
    exact le_add_of_nonneg_left (by unfold jump; split <;> norm_num)

lemma short_prob (K N : ℕ) (hk : 0 < K)
    (h : N * ((r : ℝ) + K * (H : ℝ)⁻¹) ≤ (K : ℝ) / 4) :
    MeasurableSet {ω : ℕ → Z × Fin H | charge K N ω < K} ∧
    3/4 ≤ (stream Z H r : Measure (ℕ → Z × Fin H)).real {ω | charge K N ω < K} := by
  let P := (stream Z H r : Measure (ℕ → Z × Fin H))
  have : IsProbabilityMeasure P := (stream Z H r).prop
  let J := fun (t : ℕ) (ω : ℕ → Z × Fin H) => jump (ω t) (ω (t+1))
  let C := fun (t : ℕ) (ω : ℕ → Z × Fin H) => if (ω t).2 = 0 then (K : ℝ) else 0
  have mj (t : ℕ) : Measurable (J t) := by
    let f := fun ω : ℕ → Z × Fin H => (ω t, ω (t+1))
    have mf : Measurable f := (measurable_pi_apply t).prodMk (measurable_pi_apply (t+1))
    exact (measurable_of_countable (Function.uncurry (jump (Z := Z) (H := H)))).comp mf
  have mc (t : ℕ) : Measurable (C t) :=
    (measurable_of_countable (fun z : Z × Fin H => if z.2 = 0 then (K : ℝ) else 0)).comp
      (measurable_pi_apply t)
  have ij (t : ℕ) : Integrable (J t) P := Integrable.of_bound (mj t).aestronglyMeasurable 1
    (.of_forall fun ω => by unfold J jump; split <;> norm_num)
  have ic (t : ℕ) : Integrable (C t) P := Integrable.of_bound (mc t).aestronglyMeasurable K
    (.of_forall fun ω => by unfold C; split <;> simp)
  have i : Integrable (charge K N) P :=
    integrable_finsetSum _ (fun t _ => (ij t).add (ic t))
  have m : Measurable (charge K N : (ℕ → Z × Fin H) → ℝ) :=
    Finset.measurable_fun_sum _ (fun t _ => (mj t).add (mc t))
  have hm : MeasurableSet {ω : ℕ → Z × Fin H | (K : ℝ) ≤ charge K N ω} :=
    measurableSet_le measurable_const m
  have hb : (∫ ω, charge K N ω ∂P) ≤ (K : ℝ)/4 := by
    change (∫ ω, ∑ t ∈ Finset.range N, (J t + C t) ω ∂P) ≤ _
    rw [integral_finsetSum _ (fun t _ => (ij t).add (ic t))]
    refine le_trans (Finset.sum_le_sum (fun t _ => ?_)) (by simpa [mul_add] using h :
      ∑ _t ∈ Finset.range N, ((r : ℝ) + K * (H : ℝ)⁻¹) ≤ (K : ℝ)/4)
    change (∫ ω, J t ω + C t ω ∂P) ≤ _
    rw [integral_add (ij t) (ic t)]
    refine add_le_add (jump_time r t) (le_of_eq ?_)
    rw [← correction_time (Z := Z) (H := H) r t, ← integral_const_mul]
    simp [C, P, mul_ite]
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := charge K N)
    (.of_forall (charge_nn K N)) i K
  have he : {ω : ℕ → Z × Fin H | charge K N ω < K} =
      {ω : ℕ → Z × Fin H | (K : ℝ) ≤ charge K N ω}ᶜ := by ext; simp
  rw [he]
  refine ⟨hm.compl, ?_⟩
  change 3/4 ≤ P.real _
  rw [measureReal_compl hm, probReal_univ]
  nlinarith [show (0 : ℝ) < K by positivity]

end LongTails.Proofs.MarkovOmission
