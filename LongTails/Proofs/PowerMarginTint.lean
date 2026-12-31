import LongTails.Proofs.PowerMarginScan
import LongTails.Proofs.PowerMarginDefocus

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin

noncomputable def tint (m : Model) (w r y t : ℝ) :=
  if w ≤ r then y else y-drag m t

noncomputable def pale (m : Model) (w r t : ℝ) :=
  if w ≤ r then 0 else -push m t

lemma tint_diff (m : Model) (w r y t : ℝ) :
    HasDerivAt (tint m w r y) (pale m w r t) t := by
  unfold tint pale
  split
  · exact hasDerivAt_const _ _
  exact (drag_diff m t).const_sub _

lemma tinted (m : Model) (w r y : ℝ) : Mild (tint m w r y) := by
  unfold tint
  split
  · exact Mild.const _
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (Mild.const y).add ((Mild.const (-1)).mul (drag_mild m))

lemma faded (m : Model) (w r : ℝ) : Mild (pale m w r) := by
  unfold pale
  split
  · exact Mild.const _
  simpa only [neg_one_mul] using (Mild.const (-1)).mul (push_mild m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pale_flow {u : E} {a : E → ℝ} (ha : Flow u a (fun _ => 0))
    (m : Model) (w r : ℝ) : Flow u (fun x => pale m w r (a x)) (fun _ => 0) := by
  unfold pale
  split
  · exact Flow.const _ _
  have hh : |(1:ℝ)| = 1 := by norm_num
  have hp (t : ℝ) : HasDerivAt (fun z => -push m z)
      (-(2*(hess m 1 t * bit m 1 t + grade m 1 t*(grade m 1 t * bit m 1 t)))) t :=
    (((grade_diff m hh t).mul (bit_diff m hh t)).const_mul 2).neg
  exact (scan ha hp).eq fun _ => mul_zero _

noncomputable def curve (w r : ℝ) (i : Fin n) (t : Tape n) (x : E) :=
  let b := scale w r ‖S.cool i t‖
  tint F.m w r (polarity (t i)) (F.gap i t x)*bend (w⁻¹^2) (F.gap i t x) +
    pale F.m w r (F.gap i t x)*PowerMarginMellin.slope (w⁻¹^2/b^2) (value Z w r i t x)/b^3

omit [BorelSpace E] in
lemma curve_mild (w r : ℝ) (i : Fin n) (t : Tape n) : Mild (curve Z w r i t) := by
  have h : Continuous (F.gap i t) := by unfold Forest.gap; fun_prop
  have hy : Continuous (value Z w r i t) := by unfold value; fun_prop
  let b := scale w r ‖S.cool i t‖
  have hh := ((faded F.m w r).comp h).mul
    ((slope_mild (by positivity : 0 ≤ w⁻¹^2/b^2)).comp hy)
  unfold curve
  dsimp only
  simp_rw [div_eq_mul_inv (_ * PowerMarginMellin.slope _ _) (_^3)]
  exact (((tinted F.m w r (polarity (t i))).comp h).mul
    ((bend_mild (sq_nonneg _)).comp h)).add (hh.mul (Mild.const _))

omit [BorelSpace E] in
lemma curve_past (w r : ℝ) (i : Fin n) : Past (i.val+1) (curve Z w r i) := by
  intro t u he
  have hh := he.mono (Nat.le_succ _)
  funext x
  unfold curve value ray Forest.gap
  rw [he i (by omega),S.cool_known i _ _ hh,F.hv i _ _ hh,F.hb i _ _ hh]

end LongTails.Proofs.PowerMarginBand
