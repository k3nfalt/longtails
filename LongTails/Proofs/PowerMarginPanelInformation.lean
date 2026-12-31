import LongTails.Proofs.PowerMarginPanelCollect
import LongTails.Proofs.PowerMarginPanelSeparate
import LongTails.Proofs.PowerMarginPanelBudget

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
lemma line_bound (h : C.Limit k d n) (hc : T.Cost C.s (C.δ^2)) :
    (∫ G, ∫ W, C.line D T (G-C.s • W,G)
      ∂stdGaussian (Grid k d) ∂stdGaussian (Grid k d)) ≤
      2*n*(exp (-9*C.L)+C.δ^2*2^22*C.L^8)+n*C.δ^2 := by
  have hr : 0 < C.r := by have := C.sig.1; have := C.pos; unfold r; positivity
  apply small_total (D:=C.D k d) T hc C.pos h.hk hr C.spos h.tight _
    C.δ (route D n) (route_size D n le_rfl) ⊥
  exact fun _ _ _ _ => Width.allowed_cap _ _ _ _ _ _ _ _

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma information [NeZero k] (H : C.Signal) (h : C.Limit k d n)
    (hx : ∀ t, ‖x t‖ ≤ exp C.L) (ht : C.Runs D T H) (he : 8*n*H.η ≤ 1)
    (hs : T.Cost C.s (C.δ^2)) (hc : T.Cost 1 (C.δ^2)) :
    k*(d:ℝ)/256 ≤ ∫ G, C.error T x G ∂stdGaussian (Grid k d) := by
  have hu := C.stage_two (C.invoice_light D T x)
    (fun A B Z => C.charge_all D T H x A B Z h.hk h.hd hx ht h.precise he)
  rw [C.separate D T x] at hu
  have hl := C.pos
  have h₁ := mul_le_mul_of_nonneg_left (C.line_bound D T h hs) (by positivity : 0 ≤ 64*C.L)
  have h₂ := mul_le_mul_of_nonneg_left (C.pile_bound D T hc h.expand h.ht h.angle)
    (by positivity : 0 ≤ 2^37*C.L^4)
  have hb := h.main
  unfold totalFee at hb
  linarith only [hu,h₁,h₂,hb]

end Scale

end LongTails.Proofs.PowerMarginPanel
