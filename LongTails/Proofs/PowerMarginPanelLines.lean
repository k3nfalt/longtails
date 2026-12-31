import LongTails.Proofs.PowerMarginPanelSignal

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginPolicy PowerMarginPrefix PowerMarginErosion Session

variable {n : ℕ} (D : Tree n d) (T : Experiment (Grid k d) n)
    (x : Tape n → Point d)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
noncomputable def line (p : Grid k d × Grid k d) :=
  T.truth (fun t => C.clusterFee (route D n t)) p

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
noncomputable def pile (G : Grid k d) :=
  ∑ t, (T.law G).mass n t * C.crowdFee (route D n t) G

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
noncomputable def error (G : Grid k d) :=
  ∑ t, (T.law G).mass n t * C.cut (x t) G

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma split_invoice (p : Grid k d × Grid k d) :
    C.invoice D T x p = 64*C.L*C.line D T p +
      2^37*C.L^4*C.pile D T p.2 + C.error T x p.2 := by
  unfold invoice cover line Experiment.truth pile error
  simp only [mul_add,sum_add_distrib,mul_sum]
  congr 2 <;> apply sum_congr rfl <;> intros <;> ring

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma line_light : Light (C.line D T) :=
  T.truth_light fun _ => log_light (tally_light _ _ _ _ _ _) (tally_one _ _ _ _ _ _)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma pile_light : Light (C.pile D T) :=
  light_sum fun t => light_times (T.mass t) (log_light (bank_light _ _ _) (bank_one _ _ _))

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma error_light : Light (C.error T x) := by
  apply light_sum
  intro t
  apply light_times (T.mass t)
  refine ⟨?_,C.cut_pos (x t),exp (12*C.L),fun _ => min_le_left _ _⟩
  unfold cut Mask.target
  fun_prop

lemma light_add {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Light f) (hg : Light g) :
    Light (fun p => f p + g p) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, fun p => add_nonneg (hf.pos p) (hg.pos p),
    a+b,fun p => add_le_add (ha p) (hb p)⟩

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma invoice_light : Light (C.invoice D T x) := by
  rw [show C.invoice D T x = _ from funext (C.split_invoice D T x)]
  have := C.pos
  exact light_add (light_add (light_scale (by positivity) (C.line_light D T))
    (light_scale (by positivity) ((C.pile_light D T).comp measurable_snd)))
    ((C.error_light T x).comp measurable_snd)

end Scale

end LongTails.Proofs.PowerMarginPanel
