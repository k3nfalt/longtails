import LongTails.Setups.ByzantineDistributedConvex

open MeasureTheory

namespace LongTails.Setups.ByzantineDistributedConvex

open OracleTemplate
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex

noncomputable abbrev witnessParams : Params where
  d := 1
  n := 4
  f := 1
  m := 1
  Ω := Unit
  h := fun _ => 0
  l := 0
  b := 0
  L := 1
  R := 1
  σ := 0
  B := 1
  ε := 1
  x0 := 0

noncomputable def witnessLaw : ProbabilityMeasure witnessParams.Ω :=
  ⟨Measure.dirac (), inferInstance⟩

noncomputable def witnessWorkerLaw : Fin witnessParams.n → ProbabilityMeasure witnessParams.Ω :=
  fun _ => witnessLaw

noncomputable def witnessRound : Measure (GroupSample witnessParams) :=
  Measure.pi fun _ : Fin (groups witnessParams) =>
    Measure.pi fun _ : Fin (groupSize witnessParams) =>
      (witnessLaw : Measure witnessParams.Ω)

instance : IsProbabilityMeasure witnessRound := by
  unfold witnessRound
  infer_instance

noncomputable def witnessSampleLaw : ProbabilityMeasure (Samples witnessParams) :=
  ⟨Measure.infinitePi fun _ : ℕ => witnessRound, inferInstance⟩

lemma witness_iid :
    IID (fun k (ξ : Samples witnessParams) => ξ k)
      (Measure.pi fun q : Fin (groups witnessParams) =>
        Measure.pi fun r : Fin (groupSize witnessParams) =>
          (witnessWorkerLaw (groupWorker witnessParams q r) : Measure witnessParams.Ω))
      (witnessSampleLaw : Measure (Samples witnessParams)) := by
  have hround : (Measure.pi fun q : Fin (groups witnessParams) =>
      Measure.pi fun r : Fin (groupSize witnessParams) =>
        (witnessWorkerLaw (groupWorker witnessParams q r) : Measure witnessParams.Ω)) =
      witnessRound := rfl
  rw [hround]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact measurable_pi_apply k
  · have h := ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => witnessRound)
      (X := fun _ (x : GroupSample witnessParams) => x) (fun _ => measurable_id)
    simpa [witnessSampleLaw] using h
  · intro k
    simpa [witnessSampleLaw] using
      Measure.infinitePi_map_eval (fun _ : ℕ => witnessRound) k

theorem exists_valid_and_admissible :
    ∃ (p : Params) (obj : Point p → ℝ),
      ∃ O : DistributedTemplate.Oracle (ComputeQuery p) (ComputeReply p) (CommReply p) 1,
        spec.valid p ∧ spec.admissible p obj O := by
  refine ⟨witnessParams, fun _ => (0 : ℝ),
    system witnessParams (fun _ _ _ => (0 : Point witnessParams)) witnessSampleLaw, ?_, ?_⟩
  · simp [spec, witnessParams, groups, groupSize]
  · refine ⟨convexOn_const _ convex_univ, ?_, ?_, ?_, ?_⟩
    · intro x
      simpa using hasGradientAt_const x (0 : ℝ)
    · intro x y
      simp
    · exact ⟨0, by
        refine ⟨fun x _ => by simp, ?_⟩
        simp [witnessParams]⟩
    · refine ⟨{0}, (fun _ _ _ => (0 : Point witnessParams)), witnessWorkerLaw,
        witnessSampleLaw, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_of_eq (Finset.card_singleton (0 : Fin witnessParams.n))
      · exact witness_iid
      · intro i
        exact measurable_const
      · intro i hi x ω
        simp
      · intro i hi
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact measurable_const
        · intro x
          simp
        · intro x
          simp [witnessParams]
        · intro x
          simp [witnessParams]
        · intro x
          simp [witnessParams]
      · intro i hi x ω
        simp [witnessParams]

end LongTails.Setups.ByzantineDistributedConvex
