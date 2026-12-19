import LongTails.Proofs.CurvatureInstance
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory OracleTemplate

set_option exponentiation.threshold 1024
set_option backward.isDefEq.respectTransparency false

namespace LongTails.Proofs.CurvatureProbability

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Setups.StochasticFullHessianSosp CurvatureExecution CurvatureBits
open CurvatureModel CurvatureFamily CurvatureTuning CurvatureInstance

variable {d n q : ℕ} [NeZero q] (A : Policy d)

noncomputable def joint (A : Policy d) (q n : ℕ) [NeZero q] :
    Measure (A.Seed × (ℕ → Coin q n)) :=
  (A.law : Measure _).prod (stream q n)

instance jointProb : IsProbabilityMeasure (joint A q n) := by unfold joint; infer_instance

noncomputable def mass (N : ℕ) (z : A.Seed × (ℕ → Coin q n)) :=
  ∑ t ∈ Finset.range N, boost (z.2 t)

lemma mass_stat (q n : ℕ) [NeZero q] (N : ℕ) :
    Integrable (mass A N) (joint A q n) ∧ ∫ z, mass A N z ∂joint A q n = N := by
  let F := fun (t : ℕ) (z : A.Seed × (ℕ → Coin q n)) => z.2 t
  have hp (t : ℕ) : MeasurePreserving (F t) (joint A q n) (law q n) := by
    have hk := StochasticGeneralized.infinitePi_iid (law q n)
    have hm : MeasurePreserving (fun z : ℕ → Coin q n => z t) (stream q n) (law q n) :=
      ⟨hk.measurable t, hk.marginal t⟩
    exact hm.comp measurePreserving_snd
  have hi (t : ℕ) : Integrable (fun z => boost (F t z)) (joint A q n) :=
    (hp t).integrable_comp_of_integrable (show Integrable boost (law q n) from Integrable.of_finite)
  have he (t : ℕ) : ∫ z, boost (F t z) ∂joint A q n = 1 := by
    rw [← boost_mean (B := q) (M := n)]
    exact ((integral_map (hp t).measurable.aemeasurable
      (measurable_of_finite boost).aestronglyMeasurable).symm.trans
        (by rw [(hp t).map_eq]))
  refine ⟨integrable_finsetSum _ (fun t _ => hi t), ?_⟩
  unfold mass
  rw [integral_finsetSum _ (fun t _ => hi t)]
  rw [Finset.sum_congr rfl (fun t _ => he t),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

omit [NeZero q] in
lemma integrate {I Ω : Type} [Fintype I] [Nonempty I] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : I → Set Ω) (hm : ∀ i, MeasurableSet (S i))
    (hgood : ∀ i, ENNReal.ofReal (1 / 2) ≤ μ (S i)) (cost : Ω → ℝ) (hc : Integrable cost μ)
    {T : ℝ} (ht : 0 < T) (hcost : 8 * (∫ z, cost z ∂μ) ≤ T)
    (h0 : ∀ z, 0 ≤ cost z)
    (hbad : ∀ z, cost z < T → ∑ i, ind (z ∈ S i) ≤ (Fintype.card I : ℝ) / 8) : False := by
  classical
  let C := (Fintype.card I : ℝ)
  have hC : 0 < C := by unfold C; positivity
  let f := fun i z => ind (z ∈ S i)
  have e (i : I) : f i = (S i).indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases h : z ∈ S i <;> simp [f, ind, h]
  have hi (i : I) : Integrable (f i) μ := by
    rw [e]
    exact (integrable_const _).indicator (hm i)
  have hl (i : I) : 1 / 2 ≤ ∫ z, f i z ∂μ := by
    rw [e, integral_indicator (hm i), setIntegral_const, smul_eq_mul, mul_one]
    have h := ENNReal.toReal_mono (measure_ne_top μ (S i)) (hgood i)
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hu (z : Ω) : T * ∑ i, f i z ≤ T * C / 8 + C * cost z := by
    by_cases hh : cost z < T
    · have h : ∑ i, f i z ≤ C / 8 := hbad z hh
      linarith [mul_le_mul_of_nonneg_left h ht.le, mul_nonneg hC.le (h0 z)]
    · have h : ∑ i, f i z ≤ C := by
        have h1 (i : I) : f i z ≤ 1 := by unfold f ind; split <;> norm_num
        simpa [C] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
      linarith [mul_le_mul_of_nonneg_left h ht.le, mul_le_mul_of_nonneg_left
        (le_of_not_gt hh) hC.le, mul_pos ht hC]
  have hup := integral_mono
    ((integrable_finsetSum Finset.univ fun i _ => hi i).const_mul T)
    ((integrable_const _).add (hc.const_mul C)) hu
  simp only [Pi.add_apply] at hup
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i),
    integral_add (integrable_const _) (hc.const_mul C), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hup
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlo
  change C * (1 / 2) ≤ _ at hlo
  linarith only [hup, mul_le_mul_of_nonneg_left hlo ht.le, mul_pos ht hC,
    mul_le_mul_of_nonneg_left hcost hC.le]

variable {p : Params} [NeZero (M p)] [NeZero (B p)]

lemma failure (hp : spec.valid p) (h : 2 * K p * M p ≤ p.d)
    (alg : Policy p.d) (N : ℕ) (hN : (N : ℝ) ≤ limit p) :
    ∃ θ, ¬ spec.successful p (hard h θ)
      (fun z : alg.Seed × (ℕ → Coin (B p) (M p)) =>
        execute (oracle h (r p) (a p) (B p) θ) alg (fun _ => N) z.1 z.2)
      ⟨joint alg (B p) (M p), inferInstance⟩ := by
  by_contra! hall
  let out := fun θ (z : alg.Seed × (ℕ → Coin (B p) (M p))) =>
    execute (oracle h (r p) (a p) (B p) θ) alg (fun _ => N) z.1 z.2
  let S := fun θ => {z | accurate h θ (out θ z)}
  have hm (θ) : MeasurableSet (S θ) := (closed h θ).measurableSet.preimage (hall θ).1
  have hg (θ) : ENNReal.ofReal (1 / 2) ≤ joint alg (B p) (M p) (S θ) :=
    (ENNReal.ofReal_le_ofReal (by linarith [(basic hp).2.2.2.2.1] :
      (1 : ℝ) / 2 ≤ 1 - p.δ)).trans (hall θ).2
  obtain ⟨hi, he⟩ := mass_stat alg (B p) (M p) N
  obtain ⟨hn, hM⟩ := enough hp hN
  have hb : (0 : ℝ) < B p := by exact_mod_cast (sizes hp).2.1
  have hk : (0 : ℝ) < K p := by exact_mod_cast (sizes hp).1
  have hj : (0 : ℝ) < m p := by exact_mod_cast (dimension hp).1
  refine integrate _ S hm hg (mass alg N) hi (T := K p * (m p : ℝ) * B p)
    (by positivity) (by rwa [he]) (fun z => Finset.sum_nonneg fun _ _ => boost_nonneg _) ?_
  intro z hz
  have hc : count (pulse z.2) N < K p * m p := by
    have hmass : mass alg N z = (count (pulse z.2) N : ℝ) * B p := by
      unfold mass count
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi' : (z.2 i).1.val = 0 <;> simp [pulse, boost, hi']
    rw [hmass] at hz
    exact_mod_cast lt_of_mul_lt_mul_right hz hb.le
  exact count_win h (r p) (a p) alg z.1 z.2 N (accurate h) (fun θ => must_hit hp h θ hc) hM

end LongTails.Proofs.CurvatureProbability
