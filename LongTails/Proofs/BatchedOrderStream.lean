import LongTails.Proofs.BatchedOrderAdaptive
import LongTails.Proofs.BatchedOrderRun

open MeasureTheory ProbabilityTheory
open LongTails.Setups.BatchedOrderConvex
open LongTails.Proofs.BatchedOrderRun

namespace LongTails.Proofs.BatchedOrderStream

lemma zip_law {J X : Type} [MeasurableSpace J] [MeasurableSpace X] (π : Measure J)
    (ν : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (ℕ → J) × (ℕ → X) => fun i => (z.1 i,z.2 i))
      ((Measure.infinitePi fun _ : ℕ => π).prod (Measure.infinitePi fun _ : ℕ => ν))
      (Measure.infinitePi fun _ : ℕ => π.prod ν) := by
  let zip := fun (z : (ℕ → J) × (ℕ → X)) i => (z.1 i,z.2 i)
  have hzip : Measurable zip := by dsimp [zip]; fun_prop
  refine ⟨hzip,(Measure.isProjectiveLimit_infinitePi _).unique ?_ |>.symm⟩
  intro I
  have hπ : MeasurePreserving (I.restrict (π := fun _ => J))
      (Measure.infinitePi fun _ : ℕ => π) (Measure.pi fun _ : I => π) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have hν : MeasurePreserving (I.restrict (π := fun _ => X))
      (Measure.infinitePi fun _ : ℕ => ν) (Measure.pi fun _ : I => ν) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have h := (measurePreserving_arrowProdEquivProdArrow J X I (fun _ => π) (fun _ => ν)).symm.comp (hπ.prod hν)
  rw [Measure.map_map (Finset.measurable_restrict _) hzip]
  exact h.map_eq

lemma reverse_law {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (s : Fin n → X) (i : Fin n) => s i.rev)
      (Measure.pi fun _ : Fin n => ν) (Measure.pi fun _ : Fin n => ν) := by
  have hi : iIndepFun (fun (i : Fin n) (s : Fin n → X) => s i.rev) (Measure.pi fun _ : Fin n => ν) :=
    (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)).precomp Fin.revPerm.injective
  refine ⟨by fun_prop, ?_⟩
  have h := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.rev).aemeasurable)
  simpa only [fun i => (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq] using h

lemma reversed_blocks {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (iid : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID (fun i (s : ℕ → X) => s i) ν P)
    (n m : ℕ) :
    MeasurePreserving (fun (s : ℕ → X) (t : ℕ) (i : Fin m) (j : Fin n) =>
        s (n*m*t+n*i.val+j.rev.val)) P
      (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => ν) := by
  let B := Measure.pi (fun _ : Fin n => ν)
  have hraw := OracleTemplate.FiniteVariance.infinite_block_law ν P iid.independent iid.marginal n
  let rev := fun (s : Fin n → X) (i : Fin n) => s i.rev
  have hr := reverse_law ν n
  have hs : MeasurePreserving (fun (s : ℕ → Fin n → X) t => rev (s t))
      (Measure.infinitePi fun _ : ℕ => B) (Measure.infinitePi fun _ : ℕ => B) := by
    refine ⟨by dsimp [rev]; fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => B) (fun _ => hr.measurable)]
    exact congrArg Measure.infinitePi (funext (fun _ => hr.map_eq))
  have h := OracleTemplate.StochasticGeneralized.infinitePi_iid B
  have houter := OracleTemplate.FiniteVariance.infinite_block_law B _ h.independent h.marginal m
  convert houter.comp (hs.comp hraw) using 1
  ext s t i j
  dsimp [rev]
  congr 1
  ring

lemma block_prefix {X : Type} (ξ : ℕ → X) (b start : ℕ) (j : Fin (1+b)) :
    rawBlock (prefixTape ξ) b start j = ξ (start+j.rev.val) := by
  dsimp [rawBlock,prefixTape,Fin.rev]
  congr 1
  omega

end LongTails.Proofs.BatchedOrderStream
