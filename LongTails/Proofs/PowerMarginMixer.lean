import LongTails.Proofs.PowerMarginTransport
import LongTails.Proofs.PowerMarginCollect
import LongTails.Proofs.PowerMarginSpread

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

variable {α : Type} [Fintype α] [Nonempty α] {H a : α → ℝ} {L : ℝ}
  {W : ∀ j, Duo F ι (H j) (a j)} (C : ∀ j, Cargo (W j) U)

namespace Cargo

noncomputable def predicted (C : Cargo A U) (i : Fin n) (t : Tape n) :=
  s • (C.load t (A.f i t)-C.load t (A.g i t))

lemma scaled (C : Cargo A U) (hl : 0 ≤ L) {r : ℝ} (i : Fin n) (t : Tape n)
    (hr : ‖A.S.cool i t‖ ≤ r) :
    ‖(L/h) • C.predicted i t - (L/h) • C.shift.carried i t (F.v i t)‖ ≤
      80*L*√r := by
  have hh := A.hh
  have he := (PowerMarginDrops.small (A.S.space t) i (A.S.a i t)).trans (A.layer.span i t)
  change ‖A.S.cool i t‖ ≤ 2*h^2 at he
  have ht : ‖A.S.cool i t‖ ≤ 2*h*√r := by
    have hn := (norm_nonneg _).trans hr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hn]
    nlinarith only [mul_le_mul hr he (norm_nonneg _) hn,show 0 ≤ h^2*r by positivity]
  rw [norm_sub_rev,←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ L/h*(40*(2*h*√r)) := mul_le_mul_of_nonneg_left
      ((C.bridge t i).trans (by linarith only [ht])) (by positivity)
    _ = _ := by field_simp; ring

end Cargo

noncomputable def bundle (L : ℝ) :=
  Shift.collect (fun j => L/H j) (fun j => (C j).shift)

lemma witness (W : ∀ j, Duo F ι (H j) (a j)) (i : Fin n) (t : Tape n) (hm : F.m.γ ≤ 2) :
    ∃ r, F.m.γ ≤ r ∧ r ≤ 4 ∧ (∀ j, ‖(W j).S.cool i t‖ ≤ r) ∧
      (r ≤ F.m.γ ∨ ∃ u, (F.post i i.isLt.le t).Calm u ∧ r ≤ ⟪F.v i t,u⟫) := by
  let f := fun j => ‖(W j).S.cool i t‖
  obtain ⟨j,_,hj⟩ := exists_max_image univ f univ_nonempty
  refine ⟨max F.m.γ (f j),le_max_left _ _,max_le (by linarith) ?_,
    fun k => (hj k (mem_univ _)).trans (le_max_right _ _),?_⟩
  · have he := (PowerMarginDrops.small ((W j).S.space t) i ((W j).S.a i t)).trans
      ((W j).layer.span i t)
    exact he.trans (by nlinarith [(W j).hh,(W j).hh'])
  rcases le_total (f j) F.m.γ with hh|hh
  · left; exact max_le le_rfl hh
  right
  rw [max_eq_right hh]
  exact (W j).S.slope i t (F.m.hγ.trans_le hh)

end LongTails.Proofs.PowerMarginArray
