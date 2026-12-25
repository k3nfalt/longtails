import LongTails.Proofs.StrongGrowthExecution
import LongTails.Proofs.StrongGrowthEstimate
import LongTails.Proofs.StrongGrowthDescent
import LongTails.Proofs.HighProbabilityUpperAssembly

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.StrongGrowthProcess

open LongTails.Algorithms.StrongGrowthConfidence StrongGrowthExecution StrongGrowthEstimate
open HighProbabilityPhaseOne HighProbabilityUpperAssembly HighProbabilityAdapted StrongGrowthDescent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {Ω : Type} [MeasurableSpace Ω]

lemma eval_meas {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Y : Type} [MeasurableSpace Y] :
    Measurable (fun a : ι × (ι → Y) => a.2 a.1) :=
  measurable_from_prod_countable_right fun i => measurable_pi_apply i

variable (s : Schedule) {g : E → Ω → E} (hg : Measurable (Function.uncurry g)) (x : E)
include hg

omit [CompleteSpace E] in
lemma report_meas : Measurable (Function.uncurry (report s g)) :=
  (measurable_estimate s.ε s.k s.b).comp (measurable_samples hg s.train)

lemma step_meas : Measurable (Function.uncurry (step s g)) :=
  (measurable_normalizedStep s.η).comp (measurable_fst.prodMk (report_meas s hg))

lemma point_meas (t : ℕ) : Measurable (fun z => point s g x z t) :=
  measurable_traj (step_meas s hg) x t

lemma value_meas (t : ℕ) : Measurable (fun z => value s g x z t) :=
  (report_meas s hg).comp ((point_meas s hg x t).prodMk (measurable_pi_apply t))

lemma pool_meas :
    Measurable (fun z : s.Seed × Train s Ω => pool s g x z.2 z.1) := by
  have hf : Measurable (flags s g x) := by
    refine Measurable.of_eval fun t => ?_
    exact HighProbabilityPhaseTwo.measurable_decide_of
      (measurableSet_le (value_meas s hg x t).norm measurable_const)
  have hm : Measurable (fun z : s.Seed × Train s Ω => fun t : Fin s.rounds =>
      point s g x z.2 t) := Measurable.of_eval fun t => (point_meas s hg x t).comp measurable_snd
  refine Measurable.of_eval fun i => ?_
  have hi := (measurable_of_countable (fun a : s.Seed × (Fin s.rounds → Bool) =>
    s.slot a.2 (s.rank a.1 i))).comp (measurable_fst.prodMk (hf.comp measurable_snd))
  exact eval_meas.comp (hi.prodMk hm)

omit [CompleteSpace E] in
lemma exam_meas :
    Measurable (fun w : (Fin s.width → E) × Exam s Ω => exam s g w.1 w.2) := by
  let v := fun (w : (Fin s.width → E) × Exam s Ω) (i : Fin s.width) =>
    estimate s.ε (s.n * s.k) s.b (fun j => g (w.1 i) (w.2 i j))
  have hv (i : Fin s.width) : Measurable (fun w => v w i) :=
    (measurable_estimate s.ε (s.n * s.k) s.b).comp ((measurable_samples hg s.test).comp
      (((measurable_pi_apply i).comp
        (show Measurable (fun w : (Fin s.width → E) × Exam s Ω => w.1) from measurable_fst)).prodMk
        ((measurable_pi_apply i.val).comp measurable_snd)))
  have ha : Measurable (fun w => fun i => decide (‖v w i‖ ≤ 3 * s.ε / 4)) :=
    Measurable.of_eval fun i => HighProbabilityPhaseTwo.measurable_decide_of
      (measurableSet_le (hv i).norm measurable_const)
  have hi := (measurable_of_countable s.accepted).comp ha
  exact eval_meas.comp (hi.prodMk measurable_fst)

def errors (G : E → E) (g : E → Ω → E) (y : E) : Set (Fin s.train → Ω) :=
  {v | bad s.ε (G y) (report s g y v)}

omit [CompleteSpace E] in
lemma errors_meas {G : E → E} (hG : Measurable G) :
    MeasurableSet {w : E × (Fin s.train → Ω) | w.2 ∈ errors s G g w.1} :=
  measurableSet_lt (((hG.comp measurable_fst).norm.add_const _).div_const _)
    (((report_meas s hg).sub (hG.comp measurable_fst)).norm)

end LongTails.Proofs.StrongGrowthProcess
