import LongTails.Proofs.PowerMarginPanelFee
import LongTails.Proofs.PowerMarginPanelClip

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

structure Signal where
  p : ℝ → ℝ → ℝ
  η : ℝ
  pos : 0 ≤ η
  range : ∀ a b, p a b ∈ Set.Icc (1/4:ℝ) (3/4)
  vary : ∀ a b u v, |a-u| ≤ 14*(C.σ*C.L^2) → |b-v| ≤ 14*(C.σ*C.L^2) →
    |p a b-p u v| ≤ C.δ
  stable : ∀ a b u v, |a-u| ≤ 5*C.width.u → |b-v| ≤ 5*C.width.u →
    |p a b-p u v| ≤ η

noncomputable def sensor (H : C.Signal) (A B Z : Grid k d) (hr : ‖A‖+‖B‖ ≤ exp C.L) :
    (C.start A B Z hr).Sensor where
  p := H.p
  η := H.η
  pos := H.pos
  range := H.range
  vary := H.vary
  stable := H.stable

open PowerMarginPrefix PowerMarginPolicy Session

variable {n : ℕ}

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
def Runs [NeZero k] (D : Tree n d) (T : Experiment (Grid k d) n) (H : C.Signal) :=
  ∀ G i t, (T.law G).p i t true = H.p (peak (D.ask i t).1 G) (peak (D.ask i t).2 G)

lemma route_unit (D : Tree n d) (j : ℕ) (t : Tape n) :
    ∀ i, ‖(route D j t).get i‖ ≤ 1 := by
  suffices ∀ x ∈ route D j t, ‖x‖ ≤ 1 from fun _ => this _ (List.get_mem ..)
  induction j with
  | zero => simp [route]
  | succ j ih =>
    rw [route]
    split
    · next hj =>
      let i : Fin n := ⟨n-(j+1),by omega⟩
      simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (D.ask i t).1.property,
        by simpa only [Metric.mem_closedBall,dist_zero_right] using (D.ask i t).2.property,ih⟩
    simp

noncomputable def rent (k n : ℕ) := (n:ℝ)*(8*C.δ^2+8*k*exp (-C.L))

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
noncomputable def invoice (D : Tree n d) (T : Experiment (Grid k d) n)
    (x : Tape n → Point d) (p : Grid k d × Grid k d) :=
  ∑ t, (T.law p.2).mass n t * (C.cover (route D n t) p + C.cut (x t) p.2)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma invoice_pos (D : Tree n d) (T : Experiment (Grid k d) n)
    (x : Tape n → Point d) (p : Grid k d × Grid k d) : 0 ≤ C.invoice D T x p :=
  sum_nonneg fun _ _ => mul_nonneg ((T.law _).pos _ _)
    (add_nonneg (C.cover_pos _ _) (C.cut_pos _ _))

end Scale

end LongTails.Proofs.PowerMarginPanel
