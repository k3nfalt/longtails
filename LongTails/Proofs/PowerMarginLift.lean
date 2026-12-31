import LongTails.Proofs.PowerMarginTint

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary

variable {k : ℕ}

lemma curve_mean (hw : 0 < w) (hr : 0 < r) (i : Fin n) (t : Tape n)
    (ha : ‖S.cool i t‖ ≤ r) (hk : k ≤ n) :
    let b := scale w r ‖S.cool i t‖
    let s := w⁻¹^2/b^2
    (∫ x, F.likelihood k t x * (tint F.m w r (polarity (t i)) (F.gap i t x) *
        bend s (value Z w r i t x) +
        pale F.m w r (F.gap i t x)*PowerMarginMellin.slope s (value Z w r i t x))
        ∂stdGaussian E) =
    b^3 * ∫ x, F.likelihood k t x * curve Z w r i t x ∂stdGaussian E := by
  intro b s
  have hb : 0 < b := (shape hw hr (norm_nonneg _) ha).hb
  have h : Continuous (F.gap i t) := by unfold Forest.gap; fun_prop
  have hy : Continuous (value Z w r i t) := by unfold value; fun_prop
  have hs : 0 ≤ s := by unfold s; positivity
  have hp := tinted F.m w r (polarity (t i))
  have h₁ := weighted F (((hp.comp h).mul ((bend_mild hs).comp hy)).int) k hk t
  have h₂ := weighted F ((((faded F.m w r).comp h).mul ((slope_mild hs).comp hy)).int) k hk t
  have h₃ := weighted F (((hp.comp h).mul ((Mild.const (b^3)).mul
    ((bend_mild (sq_nonneg (w⁻¹))).comp h))).int) k hk t
  simp_rw [mul_add (F.likelihood k t _)]
  rw [integral_add h₁ h₂,blur Z hw hr i t ha hk hp,← integral_add h₃ h₂,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold curve
  dsimp only
  unfold s b at *
  field_simp

lemma cast_ray (hw : 0 < w) (hr : 0 < r) (i : Fin n) (t : Tape n)
    (ha : ‖S.cool i t‖ ≤ r) (hk : k ≤ n) (u v : V) (hv : v ∈ S.space t i) :
    let b := scale w r ‖S.cool i t‖
    let s := w⁻¹^2/b^2
    (∫ x, F.likelihood k t x * (⟪v,Auxiliary.residual S k t x⟫ * (⟪u,Z.noise x⟫ *
        (tint F.m w r (polarity (t i)) (F.gap i t x)*wave s (value Z w r i t x))))
        ∂stdGaussian E) =
    ⟪S.cool i t,v⟫*(zoom w r*⟪S.cool i t,u⟫)*
      (b^3 * ∫ x, F.likelihood k t x * curve Z w r i t x ∂stdGaussian E) := by
  intro b s
  have hb : 0 < b := (shape hw hr (norm_nonneg _) ha).hb
  have hs : 0 < s := by unfold s; positivity
  have he : ⟪F.v i t,S.J v⟫ = ⟪S.cool i t,v⟫ := by
    rw [← S.ha,Shelf.cool,PowerMarginDrops.symm,
      show proj (S.space t) i v = v from Submodule.starProjection_eq_self_iff.mpr hv]
  have h₁ : Flow (S.J v) (F.gap i t) (fun _ => ⟪S.cool i t,v⟫) :=
    (ridge _ _ _).eq fun _ => he
  have h₂ : Flow (S.J v) (value Z w r i t) (fun _ => ⟪S.cool i t,v⟫) :=
    (ridge _ (ray Z w r i t) _).eq fun _ => by
      rw [ray,inner_add_left,real_inner_smul_left,Z.perp,he,mul_zero,add_zero]
  have h₃ : Flow (Z.I u) (F.gap i t) (fun _ => 0) :=
    (ridge _ _ _).eq fun _ => Z.pure i t u
  have h₄ : Flow (Z.I u) (value Z w r i t) (fun _ => zoom w r*⟪S.cool i t,u⟫) :=
    (ridge _ (ray Z w r i t) _).eq fun _ => by
      rw [ray,inner_add_left,real_inner_smul_left,Z.pure,Z.I.inner_map_map,zero_add]
  rw [double_scan Z u v hk t hs (tint_diff F.m w r (polarity (t i))) (tinted _ _ _ _)
    (faded _ _ _) h₁ h₂ h₃ h₄ (pale_flow h₃ _ _ _),curve_mean Z hw hr i t ha hk]

end LongTails.Proofs.PowerMarginBand
