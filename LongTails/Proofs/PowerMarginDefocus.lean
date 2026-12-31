import LongTails.Proofs.PowerMarginMild
import LongTails.Proofs.PowerMarginRay

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSide

variable {k : ℕ} {p : ℝ → ℝ}

omit [BorelSpace E] in
lemma value_add (w r : ℝ) (i : Fin n) (t : Tape n) (x : E) :
    value Z w r i t x = F.gap i t x + zoom w r*⟪S.cool i t,Z.noise x⟫ := by
  rw [value,ray,inner_add_left,real_inner_smul_left,Forest.gap,Z.coord]
  ring

lemma blur (hw : 0 < w) (hr : 0 < r) (i : Fin n) (t : Tape n)
    (ha : ‖S.cool i t‖ ≤ r) (hk : k ≤ n) (hp : Mild p) :
    let b := scale w r ‖S.cool i t‖
    (∫ x, F.likelihood k t x * (p (F.gap i t x) *
        bend (w⁻¹^2/b^2) (value Z w r i t x)) ∂stdGaussian E) =
    ∫ x, F.likelihood k t x * (p (F.gap i t x) *
      (b^3 * bend (w⁻¹^2) (F.gap i t x))) ∂stdGaussian E := by
  intro b
  by_cases hz : S.cool i t = 0
  · simp [b,scale,value_add,hz]
  let c := S.cool i t
  let v := ‖c‖⁻¹ • c
  let σ := zoom w r * ‖c‖
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr hz
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖c‖⁻¹ • c from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hc.ne']
  have hb : 0 < b := (shape hw hr hc.le ha).hb
  have he : b^2 = 1 - 2*w⁻¹^2*σ^2 := by
    have h : 0 < 1 - 2*w⁻¹^2*σ^2 := sqrt_pos.mp hb
    exact sq_sqrt h.le
  have hy (x : E) : value Z w r i t x = F.gap i t x + σ*⟪v,Z.noise x⟫ := by
    rw [value_add]
    change _ + _*⟪c,Z.noise x⟫ = _
    unfold v σ
    rw [real_inner_smul_left]
    field_simp
  let a (x : E) := F.likelihood k t x * p (F.gap i t x)
  let g (x : E) (z : ℝ) := bend (w⁻¹^2/b^2) (F.gap i t x + σ*z)
  have h₁ : Constant Z a := fun x u => by unfold a; rw [likely Z _ _ x u,gap Z i t x u]
  have h₂ (x : E) (u : V) : g (x + Z.I u) = g x := by unfold g; rw [gap Z i t x u]
  have h₃ : Integrable (fun x => a x * g x ⟪v,Z.noise x⟫) (stdGaussian E) := by
    unfold a g
    simp_rw [← hy,mul_assoc]
    apply weighted F _ _ hk
    exact ((hp.comp (show Continuous (F.gap i t) by unfold Forest.gap; fun_prop)).mul
      ((bend_mild (by positivity : 0 ≤ w⁻¹^2/b^2)).comp
        (show Continuous (value Z w r i t) by unfold value; fun_prop))).int
  have hh := average hv h₁ h₂ h₃
  unfold a g at hh
  simp_rw [← hy,PowerMarginHeat.transfer hb he,mul_assoc] at hh
  exact hh

end LongTails.Proofs.PowerMarginBand
