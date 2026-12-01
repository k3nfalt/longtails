import LongTails.Proofs.BatchedOrderVote
import LongTails.Proofs.BatchedOrderStream
import LongTails.Proofs.BatchedOrderTestingExecution

open MeasureTheory ProbabilityTheory OracleTemplate QueryPlan
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSampling

namespace LongTails.Proofs.BatchedOrderObservation

open BatchedOrderRun BatchedOrderAdaptive

noncomputable def reply {p : Params} {W J Ξ : Type} {n m : ℕ} (pair : W → Ball p × Ball p)
    (loss : Ball p → Ξ → ℝ) (w : W) (s : J × (Fin m → Fin n → Ξ)) : J × Bool :=
  (s.1,majority (fun i => BatchedOrderVote.bit (loss (pair w).1) (loss (pair w).2) (s.2 i)))

def group {J Ξ : Type} (b m : ℕ) (z : (ℕ → J) × ((k : ℕ) → Fin (k+1) → Ξ))
    (t : ℕ) : J × (Fin m → Fin (1+b) → Ξ) :=
  (z.1 t, fun i j => rawBlock z.2 b ((1+b)*m*t+(1+b)*i.val) j)

lemma measurable_group {J Ξ : Type} [MeasurableSpace J] [MeasurableSpace Ξ] (b m : ℕ) :
    Measurable (@group J Ξ b m) := by
  unfold group rawBlock
  fun_prop

lemma measurable_reply {p : Params} {W J Ξ : Type} [MeasurableSpace J] [MeasurableSpace Ξ]
    (pair : W → Ball p × Ball p) (loss : Ball p → Ξ → ℝ) (hm : Measurable (Function.uncurry loss))
    (n m : ℕ) (w : W) : Measurable (@reply p W J Ξ n m pair loss w) := by
  have hbit := BatchedOrderVote.measurable_bit (hm.of_uncurry_left (x := (pair w).1))
    (hm.of_uncurry_left (x := (pair w).2)) n
  apply measurable_fst.prodMk
  apply (@measurable_of_finite (Fin m → Bool) Bool _ _ _ _ (@majority m)).comp
  exact Measurable.of_eval (fun i => hbit.comp ((measurable_pi_apply i).comp measurable_snd))

lemma eval_eq {W R U S T : Type} (g : W → S → R) (f : W → T → R) (ξ : ℕ → S) (ζ : ℕ → T)
    (he : ∀ w t, g w (ξ t) = f w (ζ t)) {k : ℕ} (p : QueryPlan W R U k) (t : ℕ) :
    sampledEval g ξ p t = sampledEval f ζ p t := by
  induction p generalizing t with
  | done => rfl
  | ask w next ih => simp only [sampledEval,he,ih]

lemma execution {p : Params} {W J Ξ : Type} [MeasurableSpace J] [MeasurableSpace Ξ]
    (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ) (law : ProbabilityMeasure (ℕ → J))
    (q0 : Ball p) (pair : W → Ball p × Ball p) {k : ℕ} (plan : QueryPlan W (J × Bool) (Ball p) k)
    (b m K : ℕ) (hb : 1+b ≤ p.B) (hK : ((1+b)*m)*k ≤ K)
    (s : ℕ → J) (z : ∀ t, Fin (t+1) → Ξ) :
    execute (orderOracle p P loss)
      (QueryPlan.algorithm law none q0 _ (fun jitter => expand b m pair jitter 0 plan))
      (fun _ => K) s z = sampledEval (reply pair loss) (group b m (s,z)) plan 0 := by
  refine (execute_run law none q0 (fun jitter => expand b m pair jitter 0 plan) (orderOracle p P loss) s z hK).trans ?_
  rw [show (fun h q => (orderOracle p P loss).answer h (0,q) (z h.length)) = response p P loss z from rfl]
  rw [run_expand p P loss z b hb m pair s plan [] 0 rfl (by simp)]
  apply eval_eq
  intro w t
  rfl

lemma group_law {p : Params} {J Ξ : Type} [MeasurableSpace J] [MeasurableSpace Ξ]
    (π : Measure J) [IsProbabilityMeasure π] (ν : ProbabilityMeasure Ξ)
    (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ)
    (iid : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID (fun i (s : ℕ → Ξ) => s i) ν P)
    (b m : ℕ) :
    MeasurePreserving (@group J Ξ b m)
      ((Measure.infinitePi fun _ : ℕ => π).prod (orderOracle p P loss).law.toMeasure)
      (Measure.infinitePi fun _ : ℕ => π.prod (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (1+b) => ν.toMeasure)) := by
  let B := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (1+b) => ν.toMeasure
  let raw := fun (z : (ℕ → J) × (ℕ → Ξ)) => (z.1, prefixTape z.2)
  have hP : MeasurePreserving raw ((Measure.infinitePi fun _ : ℕ => π).prod P.toMeasure)
      ((Measure.infinitePi fun _ : ℕ => π).prod (orderOracle p P loss).law.toMeasure) :=
    (MeasurePreserving.id _).prod ⟨BatchedOrderTestingExecution.measurable_prefixTape,rfl⟩
  have hrev := BatchedOrderStream.reversed_blocks ν.toMeasure P.toMeasure iid (1+b) m
  have hz := (BatchedOrderStream.zip_law π B).comp ((MeasurePreserving.id _).prod hrev)
  refine ⟨measurable_group _ _, ?_⟩
  rw [←hP.map_eq]
  erw [Measure.map_map (measurable_group _ _) hP.measurable]
  convert hz.map_eq using 2
  funext z t
  apply Prod.ext
  · rfl
  funext i j
  exact BatchedOrderStream.block_prefix z.2 b _ j

lemma certified {p : Params} {W J Ξ : Type} [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    [MeasurableSpace Ξ] (π : Measure J) [IsProbabilityMeasure π] (ν : ProbabilityMeasure Ξ)
    (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ) (hl : Measurable (Function.uncurry loss))
    (iid : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID (fun i (s : ℕ → Ξ) => s i) ν P)
    (q0 : Ball p) (pair : W → Ball p × Ball p) {k : ℕ} (plan : QueryPlan W (J × Bool) (Ball p) k)
    (b m K : ℕ) (hb : 1+b ≤ p.B) (hK : ((1+b)*m)*k ≤ K) (valid : W → J × Bool → Prop)
    {η : ℝ} (hgood : ∀ w, (π.prod (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (1+b) => ν.toMeasure)).real
      {ω | ¬valid w (reply pair loss w ω)} ≤ η) :
    let law : ProbabilityMeasure (ℕ → J) := ⟨Measure.infinitePi fun _ : ℕ => π,inferInstance⟩
    let A := QueryPlan.algorithm law none q0 _ (fun jitter => expand b m pair jitter 0 plan)
    let O := orderOracle p P loss
    let out := fun s : A.Seed × (∀ t, O.Seed t) => execute O A (fun _ => K) s.1 s.2
    Measurable out ∧ (A.law.toMeasure.prod O.law.toMeasure).real {s | ¬BatchedOrderPlan.Follows valid plan (out s)} ≤ k*η := by
  let law : ProbabilityMeasure (ℕ → J) := ⟨Measure.infinitePi fun _ : ℕ => π,inferInstance⟩
  let g := @reply p W J Ξ (1+b) m pair loss
  have hm := measurable_reply (J := J) pair loss hl (1+b) m
  let out := fun s => sampledEval g (group b m s) plan 0
  have hOut : (fun s => execute (orderOracle p P loss)
      (QueryPlan.algorithm law none q0 _ (fun jitter => expand b m pair jitter 0 plan))
      (fun _ => K) s.1 s.2) = out := funext fun s => execution P loss law q0 pair plan b m K hb hK s.1 s.2
  dsimp only
  constructor
  · erw [hOut]
    intro E _
    exact (measurable_group _ _) (measurable_preimage g hm plan 0 E)
  · let E := {u | ¬BatchedOrderPlan.Follows valid plan u}
    have he := measurable_preimage g hm plan 0 E
    have hmap := group_law π ν P loss iid b m
    have hset : {s | ¬BatchedOrderPlan.Follows valid plan (execute (orderOracle p P loss)
          (QueryPlan.algorithm law none q0 _ (fun jitter => expand b m pair jitter 0 plan)) (fun _ => K) s.1 s.2)} =
        group b m ⁻¹' {s | sampledEval g s plan 0 ∈ E} := by
      ext s
      change (¬BatchedOrderPlan.Follows valid plan _) ↔ (¬BatchedOrderPlan.Follows valid plan _)
      rw [congrFun hOut s]
    exact (congrArg (fun T => ((Measure.infinitePi fun _ : ℕ => π).prod (orderOracle p P loss).law.toMeasure).real T) hset).le.trans
      ((hmap.measureReal_preimage he.nullMeasurableSet).le.trans (failure _ g hm valid hgood plan))

end LongTails.Proofs.BatchedOrderObservation
