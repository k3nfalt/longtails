import LongTails.Proofs.PowerMarginPaint
import LongTails.Proofs.PowerMarginAssembly

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginArray

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle


open PowerMarginOverhang PowerMarginLimits PowerMarginResponse PowerMarginSignal

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {F : Forest n E}
  {h s : ℝ}

open PowerMarginHash PowerMarginSigns PowerMarginReport

variable {d : ℕ} {A : Duo F ι h s} {U : Shelf F (Space d)}

open PowerMarginMesh PowerMarginFields PowerMarginView PowerMarginCargoPath

variable {m g b l : ℕ} [NeZero b] {R L : ℝ}

structure Chart (n b d : ℕ) [NeZero b] (L : ℝ) where
  path : Tape n → PowerMarginCarrier.Path b d (Space d)
  P : Screen n (Space d)
  loc : Fin n → Bool → Fin b
  mask : Fin n → Tape n → Bool → ℝ
  hl : 0 < L
  unit : ∀ i t o, mask i t o ∈ Set.Icc (0:ℝ) 1
  start : ∀ t, (path t).x 0 = 0
  stable : ∀ t, PowerMarginCarrier.Stable (path t) L
  online : ∀ (i : Fin n) t u, Same i t u → ∀ o, ∀ j ≤ loc i o,
    (path t).x j = (path u).x j ∧ (path t).z j = (path u).z j ∧ (path t).P j = (path u).P j
  through : ∀ (i : Fin n) t o x, proj (P.P t) (i.val+1) ((path t).P (loc i o) x) =
    proj (P.P t) (i.val+1) x

namespace Chart

variable (G : Chart n b d L)

noncomputable def tile (m g : ℕ) (h : ℝ) (i : Fin n) (t : Tape n) (o : Bool) :=
  paint m g h (G.mask i t o) ((G.path t).z (G.loc i o))

noncomputable def value (i : Fin n) (t : Tape n) (o : Bool) :=
  (G.mask i t o)^2 • (G.path t).x (G.loc i o)

noncomputable def parcel (m g : ℕ) (h : ℝ) (i : Fin n) (t : Tape n) (o : Bool) :=
  (G.mask i t o)^2 • PowerMarginCargoPath.take m g (G.path t) h (G.loc i o)

lemma tile_small (hh : 0 < h) (hg : √d < (g:ℝ)*h) (m : ℕ) (i : Fin n) (t : Tape n)
    (o : Bool) : ‖G.tile m g h i t o‖ ≤ 1 :=
  paint_bound hh hg (G.unit i t o) ((G.path t).z_small _) m

lemma parcel_error (hg : √d < (g:ℝ)*(1/2:ℝ)^l) (m : ℕ) (i : Fin n) (t : Tape n)
    (o : Bool) :
    ‖proj (G.P.P t) (i.val+1)
      (G.value i t o - ∑ j : Fin (l+1), G.parcel m g (band l j) i t o)‖ ≤
      L*(4*(1/2:ℝ)^l)+(4*l+2)*(b:ℝ)^2*(4/5:ℝ)^m := by
  simp only [value,parcel,← Finset.smul_sum,←smul_sub,map_smul,norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (G.unit i t o).1 (G.unit i t o).2))
  rw [← G.through i t o]
  refine (PowerMarginDrops.small _ _ _).trans ?_
  rw [map_sub,norm_sub_rev,← map_sub]
  exact accuracy (G.start t) G.hl.le (G.stable t) hg m _

end Chart

end LongTails.Proofs.PowerMarginArray
