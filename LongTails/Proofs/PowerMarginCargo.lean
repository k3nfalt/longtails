import LongTails.Proofs.PowerMarginDuo
import LongTails.Proofs.PowerMarginDecode
import LongTails.Proofs.PowerMarginReport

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

structure Cargo (A : Duo F ι h s) (U : Shelf F (Space d)) where
  c : Tape n → ι → Space d
  bound : ∀ t j, ‖c t j‖ ≤ 1
  stay : ∀ k t u, Same k t u → ∀ i : Fin n, i.val < k → ∀ j,
    A.f i t j ≠ 0 ∨ A.g i t j ≠ 0 → c t j = c u j
  perp : ∀ y x, ⟪A.T.J y,U.J x⟫ = 0

namespace Cargo

variable (C : Cargo A U)

noncomputable def Y (b : Bits d) (t : Tape n) :=
  diag (fun j => (encode (C.c t j)).choose b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sym (b : Bits d) (t : Tape n) : (C.Y b t).IsSymmetric := legal _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma limited (b : Bits d) (t : Tape n) (x : Vec ι) : ‖C.Y b t x‖ ≤ 20 * ‖x‖ := by
  apply PowerMarginArray.small (by norm_num)
  intro j
  exact ((encode (C.c t j)).choose_spec.2 b).trans (by linarith [C.bound t j])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma frozen (b : Bits d) : Frozen A.S (C.Y b) := by
  intro k t u he
  suffices hh : A.S.known k t ≤ LinearMap.ker (C.Y b t - C.Y b u) from
    fun x hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (hh hx))
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi,hx⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  ext j
  unfold Y
  rw [cell,cell]
  by_cases hz : A.f i t j ≠ 0 ∨ A.g i t j ≠ 0
  · exact congrArg (fun v => (encode v).choose b * x j) (C.stay k t u he i hi j hz)
  push Not at hz
  rcases hx with rfl|rfl <;> simp [A.first,A.extra,hz.1,hz.2]

noncomputable def entry (b : Bits d) (i : Fin n) (t : Tape n) :=
  vec (wave A.S (C.Y b) i t)

noncomputable def shift : Shift U where
  M i t := (decode d).comp (LinearMap.pi fun b =>
    (innerSL ℝ (A.T.J (C.entry b i t))).toLinearMap)
  past i t u he := by
    have hh (b : Bits d) : C.entry b i t = C.entry b i u :=
      congrArg vec (history A.S (C.sym b) (C.frozen b) i t u he)
    simp_rw [hh]
  null i t x := by
    change decode d (fun b => ⟪A.T.J (C.entry b i t),U.J x⟫) = 0
    simp_rw [C.perp]
    exact map_zero _

lemma bill {l m : ℕ} (ha : 0 < F.m.a) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hl : n ≤ 2^l) :
    Checked (fun i => pack F (C.shift.bump i)) (expense F h 20 l m) := by
  refine signed (g:=fun b => testVal A.T (C.entry b))
    (fun i => PowerMarginAmplify.nice _ (rest_nice F _))
    (fun b i => test_nice A.T _ i) ?_ (Real.sqrt_nonneg _) ?_
  · intro i t x
    change decode d (fun b => ⟪A.T.J (C.entry b i t),rest F (i.val+1) t x⟫) = _
    congr 1
    funext b
    rw [testVal,Auxiliary.residual,rest,inner_sub_right,inner_sub_right,PowerMarginDual.coord,
      real_inner_comm (F.signal _ _ _) (A.T.J _),real_inner_comm (A.T.row _ _ _) (C.entry _ _ _),
      Shelf.compress]
  intro b
  exact Twins.output A.Z (A.twins (C.sym b) (C.frozen b)) A.layer ha hm hl
    (by norm_num) (C.sym b) (C.frozen b) (C.limited b)

end Cargo

end LongTails.Proofs.PowerMarginArray
