import LongTails.Proofs.PowerMarginCargo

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

namespace Cargo

variable (C : Cargo A U)

noncomputable def remain (b : Bits d) (t : Tape n) (k : ℕ) :=
  (proj (A.S.space t) k).comp ((C.Y b t).comp (proj (A.S.space t) k))

omit [BorelSpace E] in
lemma start (b : Bits d) (t : Tape n) : C.remain b t 0 = C.Y b t := by
  ext1 x
  have hh (z : Vec ι) : proj (A.S.space t) 0 z = z :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [Shelf.space]; exact Submodule.mem_top)
  simp only [remain,LinearMap.comp_apply,hh]

omit [BorelSpace E] in
lemma change_entry (b : Bits d) (i : Fin n) (t : Tape n) :
    C.entry b i t = vec (C.remain b t i) - vec (C.remain b t (i.val+1)) := by
  ext
  rfl

lemma delivered {k : ℕ} (hk : k ≤ n) (t : Tape n) (x : E) :
    C.shift.carried k t x = decode d (fun b =>
      ⟪vec (C.Y b t),latent A.T x⟫ - ⟪vec (C.remain b t k),latent A.T x⟫) := by
  induction k with
  | zero =>
    simp only [C.start,sub_self,Shift.carried,upto,Nat.not_lt_zero,ite_false,
      sum_const_zero,LinearMap.zero_apply]
    exact (map_zero _).symm
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    rw [Shift.carried,PowerMarginReport.next i,LinearMap.add_apply]
    change C.shift.carried k t x + decode d (fun b => ⟪A.T.J (C.entry b i t),x⟫) = _
    rw [ih (by omega),← map_add]
    congr 1
    funext b
    rw [Pi.add_apply,←PowerMarginDual.coord,C.change_entry,inner_sub_left]
    change _ - _ + (⟪vec (C.remain b t k),latent A.T x⟫ - _) = _
    abel

omit [BorelSpace E] in
lemma low (b : Bits d) (k : Fin n) (t : Tape n) :
    |⟪A.T.a k t,vec (C.remain b t k)⟫| ≤ 40*‖A.S.cool k t‖ := by
  let P := proj (A.S.space t) k
  have hs : (C.remain b t k).IsSymmetric := by
    intro x y
    simp only [remain,LinearMap.comp_apply]
    rw [PowerMarginDrops.symm,C.sym b t,←PowerMarginDrops.symm (A.S.space t) _ x]
  let z := (1/2:ℝ) • (A.f k t+A.g k t)
  have hz : ‖P z‖ ≤ 1 := by
    apply (PowerMarginDrops.small _ _ _).trans
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [norm_add_le (A.f k t) (A.g k t),A.hf k t,A.hg k t]
  rw [A.identity _ _ _ hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 2*|⟪A.S.a k t,P (C.Y b t (P z))⟫| ≤ _
  rw [←PowerMarginDrops.symm _ _ _ (C.Y b t (P z))]
  have he := (C.limited b t (P z)).trans (show 20*‖P z‖ ≤ 20 by linarith)
  change 2*|⟪A.S.cool k t,C.Y b t (P z)⟫| ≤ _
  nlinarith only [abs_real_inner_le_norm (A.S.cool k t) (C.Y b t (P z)),
    mul_le_mul_of_nonneg_left he (norm_nonneg (A.S.cool k t))]

end Cargo

end LongTails.Proofs.PowerMarginArray
