import LongTails.Proofs.PowerMarginChart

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

namespace Chart

variable {G : Chart n b d L}

structure Piece (G : Chart n b d L) (U : Shelf F (Space d)) (m g : ℕ) (R h : ℝ) where
  W : Duo F (Tags m d g) h (h^2/R)
  ff : ∀ i t, W.f i t = G.tile m g h i t true
  gg : ∀ i t, W.g i t = G.tile m g h i t false
  perp : ∀ y x, ⟪W.T.J y,U.J x⟫ = 0

variable (D : Piece G U m g R h)

namespace Piece

lemma seen {k : ℕ} {t u : Tape n} (he : Same k t u) {i : Fin n} (hi : i.val < k)
    {o : Bool} {j : Tags m d g} (hj : G.tile m g h i t o j ≠ 0) :
    part (G.path t) h j = part (G.path u) h j := by
  rw [tile,paint_apply] at hj
  exact part_equal (G.online i t u (he.mono hi.le) o) (right_ne_zero_of_mul hj)

noncomputable def cargo : Cargo D.W U where
  c t j := (L*(12*h))⁻¹ • part (G.path t) h j
  bound t j := by
    have := G.hl
    have := D.W.hh
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact part_bound D.W.hh G.hl.le (G.stable t) _
  stay k t u he i hi j hj := by
    rw [D.ff,D.gg] at hj
    cases hj with
    | inl hf => rw [seen he hi hf]
    | inr hg => rw [seen he hi hg]
  perp := D.perp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma load_eq (i : Fin n) (t : Tape n) (o : Bool) :
    D.cargo.load t (G.tile m g h i t o) =
      (L*(12*h))⁻¹ • G.parcel m g h i t o := by
  simp only [Cargo.load,cargo,tile,paint_apply,mul_pow,parcel,PowerMarginCargoPath.take,
    Finset.smul_sum]
  exact sum_congr rfl fun j _ => by simp only [smul_smul]; congr 1; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scaled (hr : 0 < R) (i : Fin n) (t : Tape n) :
    (12*L*R/h) • D.cargo.predicted i t =
      G.parcel m g h i t true - G.parcel m g h i t false := by
  have hh := D.W.hh
  have hl := G.hl
  rw [Cargo.predicted,D.ff,D.gg,D.load_eq,D.load_eq,← smul_sub,smul_smul,smul_smul,
    show 12*L*R/h*(h^2/R)*(L*(12*h))⁻¹ = 1 by field_simp,one_smul]

end Piece

end Chart

end LongTails.Proofs.PowerMarginArray
