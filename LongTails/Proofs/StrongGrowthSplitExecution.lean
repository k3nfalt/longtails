import LongTails.Proofs.StrongGrowthSplitMeasurable
import LongTails.Proofs.BatchedExecution
import LongTails.Proofs.GapStrongGrowthAccuracy

open MeasureTheory

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open ContinuizedSimilarQuasar StochasticGradient

abbrev Block (p : Params) := Fin ((groups p+2)*batch p) → p.Ω
abbrev Draw (p : Params) := (Fin (groups p+1) → Fin (batch p) → p.Ω) × (Fin (batch p) → p.Ω)

noncomputable def unpack (p : Params) (ξ : Block p) : Draw p :=
  (fun i j => ξ (finProdFinEquiv (i.succ,j)), fun j => ξ (finProdFinEquiv (0,j)))

lemma unpack_law (p : Params) (μ : Measure p.Ω) [IsProbabilityMeasure μ] :
    let B := Measure.pi fun _ : Fin (batch p) => μ
    MeasurePreserving (unpack p) (Measure.pi fun _ : Fin ((groups p+2)*batch p) => μ)
      ((Measure.pi fun _ : Fin (groups p+1) => B).prod B) := by
  let b := batch p
  let n := groups p+2
  let B := Measure.pi fun _ : Fin b => μ
  let rows := fun ξ : Fin (n*b) → p.Ω => fun (i : Fin n) (j : Fin b) =>
    ξ (finProdFinEquiv (i,j))
  have hm : Measurable rows := Measurable.of_eval (fun i => Measurable.of_eval
    (fun j => measurable_pi_apply (finProdFinEquiv (i,j))))
  have hh : MeasurePreserving rows (Measure.pi fun _ => μ) (Measure.pi fun _ : Fin n => B) := by
    refine ⟨hm, ?_⟩
    rw [← (StochasticGeneralized.prefix_preserving μ (n*b)).map_eq,
      Measure.map_map hm (by fun_prop)]
    convert (GapStrongGrowth.iid_groups_law μ _ (StochasticGeneralized.infinitePi_iid μ) n b).map_eq using 2
    funext ξ i j
    apply congrArg ξ
    change j.val+b*i.val=i.val*b+j.val
    ring
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (groups p+2) => B) 0).comp hh
  have hz := Measure.measurePreserving_swap.comp hs
  convert hz using 1
  funext ξ
  apply Prod.ext
  · funext i j
    change _ = ξ (finProdFinEquiv (Fin.succAbove 0 i,j))
    rw [Fin.zero_succAbove]
    rfl
  · rfl

noncomputable def transition (p : Params) (g : Space p → p.Ω → Space p)
    (s : ℕ × State p) (ξ : Draw p) : ℕ × State p :=
  let warmup := s.1 < horizon p
  let x := if warmup then s.2.2.2.1 else predictor p s.2
  let v := pilotMean p g x ξ.1
  let m := batchMean p g x ξ.2
  (s.1+1, if warmup then warm p s.2 v m else cold p s.2 v m)

lemma measurable_transition (p : Params) {g : Space p → p.Ω → Space p}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : (ℕ × State p) × Draw p => transition p g z.1 z.2) := by
  classical
  unfold transition
  dsimp only
  have he := measurableSet_lt (measurable_fst.fst : Measurable (fun z : (ℕ × State p) × Draw p => z.1.1))
    (measurable_const (a := horizon p))
  have hx : Measurable (fun z : (ℕ × State p) × Draw p => if z.1.1 < horizon p then z.1.2.2.2.1 else predictor p z.1.2) := Measurable.ite he measurable_fst.snd.snd.snd.fst (measurable_predictor p measurable_fst.snd)
  have hv := measurable_pilotMean p hg hx measurable_snd.fst
  have hm := measurable_batchMean p hg hx measurable_snd.snd
  exact (by fun_prop : Measurable (fun z : (ℕ × State p) × Draw p => z.1.1+1)).prodMk
    (Measurable.ite he (measurable_warm p measurable_fst.snd hv hm) (measurable_cold p measurable_fst.snd hv hm))

lemma execute_blocks (p : Params) (g : Space p → p.Ω → Space p)
    (P : ProbabilityMeasure (ℕ → p.Ω)) (ξ : ℕ → p.Ω) (k : ℕ) :
    output p {Seed := fun _ => p.Ω, law := P, answer := fun _ (_,x) ω => g x ω}
      (k*((groups p+2)*batch p)) ξ =
    (iterateSamples (transition p g) k (0,warmState p true p.x0) (fun i => unpack p
      (fun j => ξ (i.val*((groups p+2)*batch p)+j.val)))).2.2.2.1 := by
  unfold output algorithm
  refine (execute_batched (show 0 < (groups p+2)*batch p by unfold batch; positivity)
    (blockAlgorithm p) (fun s _ => ((blockAlgorithm p).query s).2) (fun _ => decode p)
    0 P g ξ k ()).trans ?_
  let N := (groups p+2)*batch p
  let draw := fun i => unpack p (fun j => ξ (i*N+j.val))
  let step := fun i (s : ℕ × State p) => transition p g s (draw i)
  have he (k call : ℕ) (s : ℕ × State p) :
      advance step k call s =
      iterateSamples (transition p g) k s (fun i => draw (call+i.val)) := by
    induction k generalizing call s with
    | zero => rfl
    | succ k ih =>
      simp only [advance, iterateSamples, ih, Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 1
      funext i
      rw [Nat.add_right_comm call 1, Nat.add_assoc]
  have hid : (fun i (s : ℕ × State p) => (blockAlgorithm p).update s
      (decode p (fun j => g ((blockAlgorithm p).query s).2 (ξ (i*N+j.val))))) = step := by
    funext i s
    by_cases h : s.1 < horizon p <;>
      simp [step, transition, draw, blockAlgorithm, decode, unpack, pilotMean, batchMean, h]
  change (advance _ k 0 (0,warmState p true p.x0)).2.2.2.1 = _
  simp only [blockAlgorithm] at hid ⊢
  rw [hid, he]
  simp only [Nat.zero_add]
  rfl

end OracleTemplate.StrongGrowthSplit
