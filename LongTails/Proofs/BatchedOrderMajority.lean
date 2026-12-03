import LongTails.Proofs.BatchedOrderSign
import LongTails.Proofs.IIDBlocks
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Finset

namespace LongTails.Proofs.BatchedOrderMajority

lemma raw_tail {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (X : Ξ → ℝ) (hm : Measurable X) (h0 : ∫ ξ, X ξ ∂ν = 0)
    {q : ENNReal} (hq : 1 < q) {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ)
    (hX : eLpNorm X q ν ≤ ENNReal.ofReal G) {n : ℕ} (hn : 0 < n)
    (hb : 4096 * G ≤ μ * (n : ℝ) ^ (1 - q.toReal⁻¹)) :
    (Measure.pi (fun _ : Fin n => ν)).real {s | (∑ i, X (s i)) ≤ -((n : ℝ)*μ)} ≤
      1/2 - min 1 (Real.sqrt n * μ / G) / 64 := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let Y := fun (i : ℕ) (s : ℕ → Ξ) => X (s i)
  have hi : iIndepFun Y P := iIndepFun_infinitePi (fun _ => hm)
  have hmp (i : ℕ) : MeasurePreserving (fun s : ℕ → Ξ => s i) P ν :=
    measurePreserving_eval_infinitePi _ i
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((hmp i).hasLaw.identDistrib (hmp 0).hasLaw).comp hm
  have ht := BatchedOrderSign.sign_margin Y (fun i => hm.comp (measurable_pi_apply i)) hi hid
    (fun i => ((hmp i).hasLaw.integral_comp hm.aestronglyMeasurable).trans h0) hq hG hμ
    (fun i => (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (hmp i)).le.trans hX) hn hb
  let proj := fun (s : ℕ → Ξ) (i : Fin n) => s i.val
  have hip : iIndepFun (fun (i : Fin n) (s : ℕ → Ξ) => s i.val) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (fun _ => measurable_id)).precomp Fin.val_injective
  have hp : MeasurePreserving proj P (Measure.pi (fun _ : Fin n => ν)) := by
    refine ⟨by dsimp [proj]; fun_prop, ?_⟩
    simpa only [fun i => (hmp i).map_eq] using hip.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  rw [← hp.measureReal_preimage (by exact (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet)]
  have he (ω : ℕ → Ξ) := Fin.sum_univ_eq_sum_range (fun i => X (ω i)) n
  simpa only [Set.preimage, Set.mem_ofPred_eq, proj, Y, he] using ht

lemma majority_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hx : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) (hmean : ∀ i, ∫ ω, X i ω ∂P ≤ 1/2 - a) :
    P.real {ω | (n : ℝ)/2 ≤ ∑ i, X i ω} ≤ Real.exp (-2 * n * a^2) := by
  let Y := fun i ω => X i ω - ∫ z, X i z ∂P
  have hY : iIndepFun Y P := hi.comp (fun i z => z - ∫ ω, X i ω ∂P)
    (fun _ => measurable_id.sub_const _)
  have hsg (i : Fin n) : HasSubgaussianMGF (Y i) (1/4) P := by
    have hh := hasSubgaussianMGF_of_mem_Icc (μ := P) (hX i).aemeasurable
      (Filter.Eventually.of_forall (hx i))
    norm_num only [sub_zero, nnnorm_one, one_div, inv_pow, one_pow] at hh
    convert hh using 1
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY
    (s := univ) (fun i _ => hsg i) (mul_nonneg (Nat.cast_nonneg n) ha)
  have hs : (∑ i, ∫ ω, X i ω ∂P) ≤ n * (1/2-a) := by
    simpa [mul_sub] using sum_le_sum (s := univ) (fun i _ => hmean i)
  have hsub : {ω | (n : ℝ)/2 ≤ ∑ i, X i ω} ⊆ {ω | n*a ≤ ∑ i, Y i ω} := by
    intro ω hω
    change (n : ℝ)/2 ≤ ∑ i, X i ω at hω
    change n*a ≤ ∑ i, (X i ω - ∫ z, X i z ∂P)
    rw [sum_sub_distrib]
    linarith
  have hh := (measureReal_mono (μ := P) hsub).trans htail
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  convert hh using 1
  congr 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  field_simp
  ring

end LongTails.Proofs.BatchedOrderMajority
