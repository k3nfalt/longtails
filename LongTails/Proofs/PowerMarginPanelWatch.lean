import LongTails.Proofs.PowerMarginPanelBeam
import LongTails.Proofs.PowerMarginPanelGuess
import LongTails.Proofs.PowerMarginPanelExperiment
import LongTails.Proofs.PowerMarginPolicyBound

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

namespace Beam

variable (H : Beam p a)

open PowerMarginExecution PowerMarginPrefix PowerMarginPolicy Gram
open scoped unitInterval

variable [NeZero k] {n : ℕ}

noncomputable def reader (G : Grid k p.d) (z : Ball p.d × Ball p.d) : I :=
  ⟨prob p a (peak z.1 G) (peak z.2 G), by
    obtain ⟨h₁,h₂⟩ := H.range_prob (peak z.1 G) (peak z.2 G)
    constructor <;> linarith⟩

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma visible (x : Point p.d) : Measurable (fun G : Grid k p.d => peak x G) := by
  unfold peak
  have he := Finset.measurable_sup' univ_nonempty
    (f:=fun i : Fin k => fun G : Grid k p.d => ⟪embed i x,G⟫) (fun i _ => by fun_prop)
  convert he using 1
  funext G
  exact (Finset.sup'_apply univ_nonempty (fun i : Fin k => fun A : Grid k p.d => ⟪embed i x,A⟫) G).symm

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
noncomputable def watch (D : Tree n p.d) (k : ℕ) [NeZero k] : Experiment (Grid k p.d) n where
  law G := model D (H.reader G)
  safe G i t o := by
    obtain ⟨h₁,h₂⟩ := H.range_prob (peak (D.ask i t).1 G) (peak (D.ask i t).2 G)
    dsimp only [model,reader]
    split <;> linarith
  obs i t o := by
    have hm : Measurable (fun G : Grid k p.d =>
        prob p a (peak (D.ask i t).1 G) (peak (D.ask i t).2 G)) := by
      unfold prob
      refine (measurable_const.add ((power_measurable p).comp ?_)).div_const _
      unfold cap
      exact measurable_const.min (measurable_const.max
        (measurable_const.mul ((visible _).sub (visible _))))
    cases o
    · exact measurable_const.sub hm
    exact hm

end Beam

end LongTails.Proofs.PowerMarginPanel
