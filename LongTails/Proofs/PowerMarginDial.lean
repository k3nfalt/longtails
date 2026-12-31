import LongTails.Proofs.PowerMarginLift

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

noncomputable def lever (w r : ℝ) := zoom w r * min 1 (r/w)

noncomputable def phase (w r : ℝ) (i : Fin n) (t : Tape n) (x : E) :=
  tint F.m w r (polarity (t i)) (F.gap i t x) * pulse Z w r i t x / 2

open scoped Classical in
noncomputable def arc (w r : ℝ) (i : Fin n) (t : Tape n) (x : E) :=
  if active F.m.γ r ‖S.cool i t‖ then F.m.δ*capGain F.m w * curve Z w r i t x else 0

omit [BorelSpace E] in
lemma arc_mild (w r : ℝ) (i : Fin n) (t : Tape n) : Mild (arc Z w r i t) := by
  unfold arc
  split
  · exact (Mild.const _).mul (curve_mild _ _ _ _ _)
  exact Mild.const _

omit [BorelSpace E] in
lemma arc_past (w r : ℝ) (i : Fin n) : Past (i.val+1) (arc Z w r i) := by
  intro t u he
  funext x
  unfold arc
  rw [curve_past Z w r i _ _ he,S.cool_known _ _ _ (he.mono (Nat.le_succ _))]

lemma dial (hw : 0 < w) (hr : 0 < r) (i : Fin n) (t : Tape n) {k : ℕ} (hk : k ≤ n)
    (u v : V) (hv : v ∈ S.space t i) :
    (∫ x, F.likelihood k t x * (⟪v,Auxiliary.residual S k t x⟫ *
        (⟪u,Z.noise x⟫ * phase Z w r i t x)) ∂stdGaussian E) =
    lever w r * ∫ x, F.likelihood k t x *
      (arc Z w r i t x * ⟪S.cool i t,u⟫ * ⟪S.cool i t,v⟫) ∂stdGaussian E := by
  by_cases ha : active F.m.γ r ‖S.cool i t‖
  · let b := scale w r ‖S.cool i t‖
    let s := w⁻¹^2/b^2
    let C := min 1 (r/w) * F.m.δ * capGain F.m w / b^3
    have hb : 0 < b := (shape hw hr (norm_nonneg _) ha.1).hb
    have he (x : E) :
        F.likelihood k t x * (⟪v,Auxiliary.residual S k t x⟫ *
          (⟪u,Z.noise x⟫ * phase Z w r i t x)) =
        C * (F.likelihood k t x * (⟪v,Auxiliary.residual S k t x⟫ * (⟪u,Z.noise x⟫ *
          (tint F.m w r (polarity (t i)) (F.gap i t x)*wave s (value Z w r i t x))))) := by
      rw [phase,pulse,ite_eq_left ha,tone,PowerMarginKernel.bell]
      unfold C s b
      ring
    have hf (x : E) :
        F.likelihood k t x * (arc Z w r i t x * ⟪S.cool i t,u⟫ * ⟪S.cool i t,v⟫) =
        (F.m.δ*capGain F.m w * ⟪S.cool i t,u⟫ * ⟪S.cool i t,v⟫) *
          (F.likelihood k t x * curve Z w r i t x) := by
      rw [arc,ite_eq_left ha]
      ring
    simp_rw [he,hf]
    rw [integral_const_mul,integral_const_mul,cast_ray Z hw hr i t ha.1 hk u v hv]
    unfold C lever b at *
    field_simp
  simp [phase,pulse,arc,ha]

namespace Strip

noncomputable def dialer (Z : Auxiliary S) (H : Strip S h r w) :=
  if w ≤ r then (H.lamp Z).wave else (H.lamp Z).center F

variable (H : Strip S h r w)

omit [BorelSpace E] in
lemma detail (i : Fin n) (t : Tape n) (x : E) :
    H.dialer Z i t x =
      phase Z w r i t x • (PowerMarginWalk.beam (arm (h:=h) (S:=S) i t)).toContinuousLinearMap := by
  unfold dialer phase tint
  split
  · rfl
  unfold Lamp.center Lamp.amp PowerMarginWalk.State.rise
  change (((if t i then (1:ℝ) else 0)-bit F.m 1 (F.gap i t x))*pulse Z w r i t x) • _ = _
  congr 1
  cases hti : t i <;> simp [polarity,bit,PowerMarginLogit.chance,drag] <;> ring

end Strip

end LongTails.Proofs.PowerMarginBand
