import LongTails.Proofs.PowerMarginLocal
import LongTails.Proofs.PowerMarginJoined

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

def active (γ r x : ℝ) := x ≤ r ∧ (r/2 < x ∨ r ≤ γ)

noncomputable def zoom (w r : ℝ) := w/(2*r)

noncomputable def scale (w r x : ℝ) := √(1 - 2*w⁻¹^2*(zoom w r*x)^2)

noncomputable def ray (w r : ℝ) (i : Fin n) (t : Tape n) :=
  F.v i t + zoom w r • Z.I (S.cool i t)

noncomputable def value (w r : ℝ) (i : Fin n) (t : Tape n) (x : E) :=
  ⟪ray Z w r i t,x⟫ + F.b i t

open scoped Classical in
noncomputable def pulse (w r : ℝ) (i : Fin n) (t : Tape n) (x : E) :=
  if active F.m.γ r ‖S.cool i t‖ then
    min 1 (r/w) * tone F.m w (scale w r ‖S.cool i t‖) (value Z w r i t x)
  else 0

lemma shape (hw : 0 < w) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ r) :
    Shape w (scale w r x) := by
  refine fit hw ?_
  unfold zoom
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

omit [BorelSpace E] in
lemma peak (hw : 0 < w) (hr : 0 < r) (h : r ≤ 2) (i : Fin n) (t : Tape n) (x : E) :
    pulse Z w r i t x ^ 2 ≤ 384*F.m.δ^2*r := by
  unfold pulse
  split
  · rename_i ha
    exact amplitude _ (shape hw hr (norm_nonneg _) ha.1) hr h _
  rw [zero_pow (by decide : 2 ≠ 0)]
  positivity

omit [BorelSpace E] in
lemma known (w r : ℝ) (i : Fin n) : Past i (pulse Z w r i) := by
  intro t u he
  funext x
  unfold pulse value ray
  rw [S.cool_known i _ _ he,F.hv i _ _ he,F.hb i _ _ he]

omit [BorelSpace E] in
lemma along (w r : ℝ) (i : Fin n) (t : Tape n) {v : V} (hv : v ∈ S.space t i) :
    ⟪ray Z w r i t,Z.shift (zoom w r) v⟫ = 0 := by
  rw [ray,Auxiliary.shift,inner_sub_right,inner_add_left,real_inner_smul_left,
    Z.pure,Z.I.inner_map_map,real_inner_smul_right,inner_add_left,real_inner_smul_left,
    Z.perp,← S.ha,Shelf.cool,PowerMarginDrops.symm,
    show proj (S.space t) i v = v from Submodule.starProjection_eq_self_iff.mpr hv]
  ring

omit [BorelSpace E] in
lemma still (w r : ℝ) (i : Fin n) (t : Tape n) {v : V} (hv : v ∈ S.space t i) :
    Flow (Z.shift (zoom w r) v) (pulse Z w r i t) (fun _ => 0) := by
  unfold pulse
  split
  · intro x
    have hy : HasFDerivAt (value Z w r i t) (innerSL ℝ (ray Z w r i t)) x :=
      (innerSL ℝ _).hasFDerivAt.add_const _
    refine ⟨_,(((smooth F.m w (scale w r ‖S.cool i t‖) _).hasFDerivAt.comp x
      hy).const_smul (min 1 (r/w))),?_⟩
    simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      along Z w r i t hv,map_zero,smul_zero]
  exact Flow.const _ _

end LongTails.Proofs.PowerMarginBand
open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

lemma focused (hw : 0 < w) (hr : 0 < r) (hu : r ≤ 2) (hf : w ≤ r) (hγ : F.m.γ ≤ 2)
    (i : Fin n) (t : Tape n) :
    (∫ x, F.likelihood i t x * (pulse Z w r i t x)^2 ∂stdGaussian E) ≤
      6144*F.m.δ^2*w^2/r * weight F i t := by
  have hpi := alive F i i.isLt.le t
  unfold pulse
  by_cases ha : active F.m.γ r ‖S.cool i t‖
  · simp only [ite_eq_left ha,min_eq_left ((one_le_div hw).mpr hf),one_mul]
    have hs := shape hw hr (norm_nonneg _) ha.1
    rcases ha.2 with hx|hx
    · apply localized F.m hs hr (hf.trans hu) (F.post i i.isLt.le t) (ray Z w r i t) (F.b i t)
      let v := ‖S.cool i t‖⁻¹ • S.cool i t
      have hp : 0 < ‖S.cool i t‖ := lt_trans (by positivity) hx
      have hv : v ∈ S.space t i :=
        Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
      have hn : ‖v‖ = 1 := by
        unfold v
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
      refine ⟨S.J v,S.calm _ t hv hn,hx.le.trans ?_⟩
      rw [ray,inner_add_left,real_inner_smul_left,Z.perp,mul_zero,add_zero,← S.ha,
        ← show proj (S.space t) i v = v from Submodule.starProjection_eq_self_iff.mpr hv,
        ← PowerMarginDrops.symm]
      change ‖S.cool i t‖ ≤ ⟪S.cool i t,‖S.cool i t‖⁻¹ • S.cool i t⟫
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,
        inv_mul_cancel₀ hp.ne',one_mul]
    rw [weight,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (present F i i.isLt.le t x).le (sq_nonneg _))
      (((F.post i i.isLt.le t).int).const_mul _) (ae_of_all _ fun x => ?_)
    change F.likelihood i t x * _ ≤ _ * F.likelihood i t x
    rw [mul_comm (F.likelihood i t x)]
    refine mul_le_mul_of_nonneg_right ((small F.m hγ hs (hf.trans hu) _).trans ?_)
      (present F i i.isLt.le t x).le
    have hδ := F.m.hδ
    gcongr; norm_num
  simp only [ite_eq_right ha,zero_pow (by decide : 2 ≠ 0),mul_zero,integral_zero]
  positivity

end LongTails.Proofs.PowerMarginBand
