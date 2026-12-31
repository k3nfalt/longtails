import LongTails.Proofs.PowerMarginFusion

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

noncomputable def curvature (F : Forest n E) (i : Fin n) (t : Tape n) (x : E) :=
  hess F.m (polarity (t i)) (F.gap i t x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma curved (ha : 0 < F.m.a) (k : Fin n) (t : Tape n) :
    Mild (curvature F k t) :=
  (hess_mild F.m ha (polar _)).comp (show Continuous (F.gap k t) by unfold Forest.gap; fun_prop)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma curved_past (F : Forest n E) (k : Fin n) : Past (k.val+1) (curvature F k) := by
  intro t u he
  funext x
  have hh := he.mono (Nat.le_succ k.val)
  rw [curvature,curvature,Forest.gap,Forest.gap,he k (by omega),F.hv _ _ _ hh,F.hb _ _ _ hh]

omit [BorelSpace E] in
lemma Layer.comp (H : Layer S h) (k : Fin n) (t : Tape n) (x : E) :
    |curvature F k t x - piece F k t x| * ‖S.cool k t‖^2 ≤ 1024*h^2 * leak S k t x := by
  refine (mul_le_mul_of_nonneg_right (error F.m (polar (t k)) (F.gap k t x))
    (sq_nonneg _)).trans ?_
  have hx := mul_le_mul_of_nonneg_right (H.length k t)
    (show 0 ≤ ‖S.cool k t‖*mag F.m (F.gap k t x)^2 by positivity)
  unfold leak
  nlinarith [show 0 ≤ h^2*F.m.δ^2 by positivity]

noncomputable def overhead (l m : ℕ) (K B : ℝ) :=
  B^2*(11+32*m)+ exp 4*(m+2)*((m+1)*slack l m K B)

variable {Z}

lemma Control.curvature_bound (hc : Control Z D l h K B Q) (H : Layer S h)
    (ha : 0 < F.m.a) {m : ℕ} (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) {u : ℕ → ℝ} (hu : Test u) :
    |tally (record F (curvature F)) (tap S h D) u| ≤ overhead l m K B * Q^2 := by
  have ht := hc.melt H ha hm hu
  have hi (k : Fin n) (t : Tape n) : Mild (piece F k t) :=
    (Mild.const _).mul ((raw_mild F.m ha).comp
      (show Continuous (F.gap k t) by unfold Forest.gap; fun_prop))
  have hh := H.diff hm (by positivity : 0 ≤ 1024*h^2) hc.hb hc.hf hu (curved ha)
    hi H.comp
  have hb : B^2*(1024*h^2)*(n*(F.m.δ^2*(11+32*m))) ≤ B^2*(11+32*m)*Q^2 := by
    convert mul_le_mul_of_nonneg_left hc.hn
      (show 0 ≤ B^2*(11+32*(m:ℝ)) by positivity) using 1
    unfold price; ring
  have hh' := (abs_sub_abs_le_abs_sub _ _).trans (hh.trans hb)
  unfold overhead
  linarith only [hh',ht]

end LongTails.Proofs.PowerMarginBand
