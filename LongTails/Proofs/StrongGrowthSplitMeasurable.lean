import LongTails.Proofs.StrongGrowthSplitSampling
import LongTails.Proofs.StrongGrowthSplitCold

open MeasureTheory

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

variable {X : Type*} [MeasurableSpace X] (p : Params)

@[fun_prop] lemma measurable_project {x : X → Space p} (hx : Measurable x) :
    Measurable (fun t => project p (x t)) :=
  ((measurable_clip (E := Space p) p.R).comp (hx.sub_const p.x0)).const_add p.x0

@[fun_prop] lemma measurable_ratio {A : X → ℝ} (hA : Measurable A) :
    Measurable (fun t => ratio p (A t)) := by unfold ratio; fun_prop

@[fun_prop] lemma measurable_increment {A : X → ℝ} {v : X → Space p}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun t => increment p (A t) (v t)) := by unfold increment; fun_prop

@[fun_prop] lemma measurable_predictor {s : X → State p} (hs : Measurable s) :
    Measurable (fun t => predictor p (s t)) := by unfold predictor; fun_prop

@[fun_prop] lemma measurable_warmState (active : Bool) {x : X → Space p} (hx : Measurable x) :
    Measurable (fun t => warmState p active (x t)) := by unfold warmState; fun_prop

lemma measurable_warm {s : X → State p} {v m : X → Space p}
    (hs : Measurable s) (hv : Measurable v) (hm : Measurable m) :
    Measurable (fun t => warm p (s t) (v t) (m t)) := by
  unfold warm
  apply Measurable.ite _ (by fun_prop) (by fun_prop)
  simpa only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, ← Set.ofPred_or] using
    (measurableSet_eq_fun hs.fst measurable_const).union (measurableSet_le hv.norm measurable_const)

@[fun_prop] lemma measurable_variable_clip {v : X → Space p} {c : X → ℝ}
    (hv : Measurable v) (hc : Measurable c) :
    Measurable (fun t => clip (c t) (v t)) := by
  unfold clip
  exact Measurable.ite (measurableSet_le hv.norm hc) hv ((hc.div hv.norm).smul hv)

lemma measurable_cold {s : X → State p} {v m : X → Space p}
    (hs : Measurable s) (hv : Measurable v) (hm : Measurable m) :
    Measurable (fun t => cold p (s t) (v t) (m t)) := by
  unfold cold
  dsimp only
  apply Measurable.ite (measurableSet_le measurable_const hs.snd.fst) hs
  fun_prop

lemma measurable_batchMean {g : Space p → p.Ω → Space p}
    (hg : Measurable (Function.uncurry g)) {x : X → Space p} (hx : Measurable x)
    {ξ : X → Fin (batch p) → p.Ω} (hξ : Measurable ξ) :
    Measurable (fun t => batchMean p g (x t) (ξ t)) := by
  unfold batchMean
  exact (Finset.measurable_sum Finset.univ fun j _ =>
    hg.comp (hx.prodMk ((measurable_pi_apply j).comp hξ))).const_smul (1/(batch p : ℝ))

lemma measurable_pilotMean {g : Space p → p.Ω → Space p}
    (hg : Measurable (Function.uncurry g)) {x : X → Space p} (hx : Measurable x)
    {ξ : X → Fin (groups p+1) → Fin (batch p) → p.Ω} (hξ : Measurable ξ) :
    Measurable (fun t => pilotMean p g (x t) (ξ t)) :=
  MultiplicativeRobustEstimator.measurable_medoid.comp (Measurable.of_eval fun i =>
    measurable_batchMean p hg hx ((measurable_pi_apply i).comp hξ))

end OracleTemplate.StrongGrowthSplit
