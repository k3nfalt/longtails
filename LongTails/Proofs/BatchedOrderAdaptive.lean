import LongTails.Proofs.BatchedOrderPlan
import LongTails.Proofs.BatchedOrderSmallMoments
import LongTails.Proofs.AdaptiveIID

open MeasureTheory ProbabilityTheory OracleTemplate
open OracleTemplate.QueryPlan

namespace LongTails.Proofs.BatchedOrderAdaptive

variable {Q R U Ω : Type*}

lemma eval_shift (g : Q → Ω → R) (ξ : ℕ → Ω) {k : ℕ} (p : QueryPlan Q R U k)
    (n t : ℕ) : sampledEval g (fun i => ξ (n+i)) p t = sampledEval g ξ p (n+t) := by
  induction p generalizing t with
  | done => rfl
  | ask q f ih => simp only [sampledEval,ih,Nat.add_assoc]

lemma measurable_preimage [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Countable R] (g : Q → Ω → R) (hm : ∀ q, Measurable (g q))
    {k : ℕ} (p : QueryPlan Q R U k) (t : ℕ) (E : Set U) :
    MeasurableSet {s | sampledEval g s p t ∈ E} := by
  induction p generalizing t with
  | done u =>
    by_cases h : u ∈ E <;> simp [sampledEval,h]
  | ask q f ih =>
    have he : {s | sampledEval g s (.ask q f) t ∈ E} =
        ⋃ r : R, {s | g q (s t) = r} ∩ {s | sampledEval g s (f r) (t+1) ∈ E} := by
      ext s
      simp [sampledEval]
    rw [he]
    exact MeasurableSet.iUnion fun r => ((hm q).comp (measurable_pi_apply t)
      (measurableSet_singleton r)).inter (ih r (t+1))

lemma failure [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSingletonClass R] [Fintype R]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (g : Q → Ω → R) (hm : ∀ q, Measurable (g q))
    (valid : Q → R → Prop) {η : ℝ} (hv : ∀ q, ν.real {s | ¬valid q (g q s)} ≤ η)
    {k : ℕ} (p : QueryPlan Q R U k) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real {s | ¬BatchedOrderPlan.Follows valid p (sampledEval g s p 0)} ≤ k*η := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let tail := fun (s : ℕ → Ω) (j : ℕ) => s (1+j)
  have hid := OracleTemplate.StochasticGeneralized.infinitePi_iid ν
  have htail : MeasurePreserving tail P P := measurePreserving_snd.comp (hid.prefix_tail_law 1)
  have hhead : MeasurePreserving (fun s : ℕ → Ω => s 0) P ν := measurePreserving_eval_infinitePi _ 0
  induction p with
  | done u =>
    have he : {s | ¬BatchedOrderPlan.Follows valid (.done u) (sampledEval g s (.done u) 0)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => h (.done _)
    simp [he]
  | @ask k q f ih =>
    let A := fun (s : ℕ → Ω) => g q (s 0)
    let E := fun r => {s | ¬BatchedOrderPlan.Follows valid (f r) (sampledEval g s (f r) 0)}
    have hE r : MeasurableSet (E r) := measurable_preimage g hm (f r) 0 {u | ¬BatchedOrderPlan.Follows valid (f r) u}
    have hind : IndepFun A tail P :=
      (hid.prefix_tail_independent 1).comp ((hm q).comp (measurable_pi_apply (0 : Fin 1))) measurable_id
    have hA : Measurable A := (hm q).comp (measurable_pi_apply 0)
    let T := {s | ¬valid q (A s)}
    have hT : P.real T ≤ η := by
      have hmeas : MeasurableSet {ω | ¬valid q (g q ω)} :=
        (hm q) (Set.to_countable {r | ¬valid q r}).measurableSet
      exact (hhead.measureReal_preimage hmeas.nullMeasurableSet).le.trans (hv q)
    let W := fun r => (A ⁻¹' {r}) ∩ tail ⁻¹' E r
    have hW (r : R) : P.real (W r) ≤ P.real (A ⁻¹' {r}) * (k*η) := by
      have he := hind.measure_inter_preimage_eq_mul {r} (E r) (measurableSet_singleton _) (hE r)
      dsimp only [W,measureReal_def]
      rw [he,ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left ((htail.measureReal_preimage (hE r).nullMeasurableSet).le.trans (ih r)) ENNReal.toReal_nonneg
    have hsum : ∑ r, P.real (A ⁻¹' {r}) = 1 := by
      have h := sum_measure_preimage_singleton (μ := P) Finset.univ (fun r _ => hA (measurableSet_singleton r))
      simpa [measureReal_def,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] using congrArg ENNReal.toReal h
    have hsub : {s | ¬BatchedOrderPlan.Follows valid (.ask q f) (sampledEval g s (.ask q f) 0)} ⊆
        T ∪ ⋃ r ∈ (Finset.univ : Finset R), W r := by
      intro s hs
      by_cases hgood : valid q (A s)
      · right
        refine Set.mem_iUnion₂.mpr ⟨A s, Finset.mem_univ _, rfl, ?_⟩
        intro h
        apply hs
        apply BatchedOrderPlan.Follows.ask hgood
        change BatchedOrderPlan.Follows valid (f (A s)) (sampledEval g s (f (A s)) 1)
        simpa only [E,Set.mem_preimage,Set.mem_ofPred_eq,tail,eval_shift,Nat.add_zero] using h
      · exact Or.inl hgood
    have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have hwu := (BatchedOrderSmallMoments.real_union_bound (P := P) Finset.univ W).trans
      (Finset.sum_le_sum (fun r _ => hW r))
    rw [← Finset.sum_mul,hsum,one_mul] at hwu
    push_cast
    linarith

end LongTails.Proofs.BatchedOrderAdaptive
