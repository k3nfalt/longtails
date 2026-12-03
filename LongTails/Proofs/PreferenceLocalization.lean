import LongTails.Proofs.PreferenceSampling
import LongTails.Proofs.PreferenceLocalObjective
import LongTails.Proofs.DuelingReferenceSampling

open MeasureTheory OracleTemplate Set Metric
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Proofs.PreferenceSampling

namespace LongTails.Proofs.PreferenceLocalization

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {g : Pair d → Ω → Bool}

lemma localPoint_measurable (ρ : ℝ) : Measurable (Function.uncurry (localPoint (d := d) ρ)) := by
  apply DuelingReferenceSampling.measurable_retract.comp
  change Measurable (fun z : Ball d × Ball d => (1-ρ) • (z.1 : Point d) + ρ • (z.2 : Point d))
  fun_prop

lemma localPoint_value {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (x z : Ball d) :
    (localPoint ρ x z : Point d) = (1-ρ) • (x:Point d)+ρ • (z:Point d) :=
  DuelingReferenceDrift.retract_eq (DuelingReferenceDrift.convex_ball x.property z.property hρ hρ')

noncomputable def marked (g : Pair d → Ω → Bool) (ρ : ℝ) (q : Pair d) (z : Ball d × Ω) : Bool :=
  g (localPoint ρ z.1 q.1,localPoint ρ z.1 q.2) z.2

lemma marked_measurable (hg : Measurable (Function.uncurry g)) (ρ : ℝ) :
    Measurable (Function.uncurry (marked g ρ)) := by
  change Measurable (Function.uncurry g ∘ (fun z : Pair d × (Ball d × Ω) =>
    ((localPoint ρ z.2.1 z.1.1,localPoint ρ z.2.1 z.1.2),z.2.2)))
  apply hg.comp
  exact (((localPoint_measurable ρ).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))).prodMk
    ((localPoint_measurable ρ).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))).prodMk
      (measurable_snd.comp measurable_snd)

omit [MeasurableSpace Ω] in
lemma transform_eval {Q R Y : Type} (a : Q → R) (g : R → Ω → Bool) (ξ : ℕ → Ω)
    {n : ℕ} (plan : QueryPlan Q Bool Y n) (i : ℕ) :
    QueryPlan.sampledEval g ξ (transformQuery a plan) i = QueryPlan.sampledEval (fun q => g (a q)) ξ plan i := by
  induction plan generalizing i with
  | done => rfl
  | ask q b ih => exact ih _ _

omit [MeasurableSpace Ω] in
lemma marked_eval (ρ : ℝ) (x : Ball d) (ξ : ℕ → Ω) {Y : Type} {n : ℕ} (plan : QueryPlan (Pair d) Bool Y n) (i : ℕ) :
    QueryPlan.sampledEval (marked g ρ) (fun j => (x,ξ j)) plan i =
      QueryPlan.sampledEval (fun q ω => marked g ρ q (x,ω)) ξ plan i := by
  induction plan generalizing i with
  | done => rfl
  | ask q b ih => exact ih _ _

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Block (Pair d) Unit (Ball d)) (ρ : ℝ)

omit [MeasurableSpace Ω] in
lemma centered_eval (x : Ball d) (sd : A.Seed) (ξ : ℕ → Ω) :
    QueryPlan.sampledEval g ξ ((atCenter A ρ).plan x sd) 0 =
      localPoint ρ x (QueryPlan.sampledEval (marked g ρ) (fun j => (x,ξ j)) (A.plan () sd) 0) := by
  change QueryPlan.sampledEval g ξ ((transformQuery _ (A.plan () sd)).map _) 0 = _
  rw [QueryPlan.sampledEval_map,transform_eval,marked_eval]
  rfl

set_option maxHeartbeats 1500000 in
noncomputable def centeredModel
    (M : Model ((Measure.dirac (center d)).prod ν) (marked g ρ) A) : Model ν g (atCenter A ρ) := by
  let ξ₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  let tape := Measure.infinitePi fun _ : ℕ => ν
  let read := fun s : A.Seed × (ℕ → Ω) => (s.1,fun i : Fin A.calls => s.2 i.val)
  let μ := ((A.law : Measure A.Seed).prod tape).map read
  have hr : Measurable read := measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd)
  let pad := fun (u : Fin A.calls → Ω) (i : ℕ) => if h : i < A.calls then u ⟨i,h⟩ else ξ₀
  have hp (i : ℕ) : Measurable (fun u => pad u i) := by
    by_cases h : i < A.calls
    · simp only [pad,dite_eq_left h]; exact measurable_pi_apply _
    · simp only [pad,dite_eq_right h]; exact measurable_const
  let val := fun (x : Ball d) (s : A.Seed × (Fin A.calls → Ω)) =>
    localPoint ρ x (QueryPlan.sampledEval (marked g ρ) (fun j => (x,pad s.2 j)) (A.plan () s.1) 0)
  have hval : Measurable (Function.uncurry val) := by
    let inject := fun z : Ball d × (A.Seed × (Fin A.calls → Ω)) => (z.2.1,fun j => (z.1,pad z.2.2 j))
    have hm : Measurable inject := (measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i =>
      measurable_fst.prodMk ((hp i).comp (measurable_snd.comp measurable_snd)))
    let ev := fun s : A.Seed × (ℕ → Ball d × Ω) => QueryPlan.sampledEval (marked g ρ) s.2 (A.plan () s.1) 0
    have hev : Measurable ev := M.actual_measurable ()
    have he : Measurable (ev ∘ inject) := hev.comp hm
    let pair := fun z : Ball d × (A.Seed × (Fin A.calls → Ω)) => (z.1,ev (inject z))
    have hpair : Measurable pair := measurable_fst.prodMk he
    have hc : Measurable ((Function.uncurry (localPoint (d := d) ρ)) ∘ pair) := (localPoint_measurable ρ).comp hpair
    exact hc
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  refine ⟨A.Seed × (Fin A.calls → Ω),⟨μ,hμ⟩,val,hval,⟨read,⟨hr,rfl⟩,?_,?_⟩⟩
  · intro sd ξ ζ h
    exact Prod.ext rfl (funext fun i => h i.val i.isLt)
  · intro x sd ξ
    rw [centered_eval (g := g) A ρ x sd ξ]
    apply congrArg (localPoint ρ x)
    apply SurjectiveConfidenceExecution.sampledEval_congr
    intro i _ hi
    have h : i < A.calls := by simpa using hi
    simp [pad,read,h]

lemma centered_probability
    (M : Model ((Measure.dirac (center d)).prod ν) (marked g ρ) A)
    (x : Ball d) (N : Model ν (fun q ω => marked g ρ q (x,ω)) A) (S : Set (Ball d)) (hS : MeasurableSet S) :
    let H := centeredModel ν A ρ M
    (H.law : Measure H.Draw).real {z | H.val x z ∈ S} =
      (N.law : Measure N.Draw).real {z | localPoint ρ x (N.val () z) ∈ S} := by
  intro H
  have hS' := hS.preimage ((localPoint_measurable ρ).of_uncurry_left (x := x))
  rw [← H.actual_probability x S hS]
  change _ = (N.law : Measure N.Draw).real {z | N.val () z ∈ (localPoint ρ x) ⁻¹' S}
  rw [← N.actual_probability () _ hS']
  congr 1
  ext z
  change QueryPlan.sampledEval g z.2 ((atCenter A ρ).plan x z.1) 0 ∈ S ↔ _
  rw [centered_eval (g := g) A ρ x z.1 z.2,marked_eval]
  rfl

end

end LongTails.Proofs.PreferenceLocalization
