import LongTails.Proofs.PowerMarginRemain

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
open scoped BigOperators

namespace Cargo

variable (C : Cargo A U)

noncomputable def load (t : Tape n) (z : Vec ι) :=
  ∑ j, (z j)^2 • C.c t j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma recover (t : Tape n) (z : Vec ι) :
    decode d (fun b => ⟪quad z,vec (C.Y b t)⟫) = C.load t z := by
  have he : (fun b => ⟪quad z,vec (C.Y b t)⟫) =
      ∑ j, (z j)^2 • (encode (C.c t j)).choose := by
    funext b
    simp only [Y,scalar,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,(encode _).choose_spec.1]

lemma bridge (t : Tape n) (k : Fin n) :
    ‖C.shift.carried k t (F.v k t) -
      s • (C.load t (A.f k t)-C.load t (A.g k t))‖ ≤ 40*‖A.S.cool k t‖ := by
  have he (v : Mat ι) : ⟪v,latent A.T (F.v k t)⟫ = ⟪A.T.a k t,v⟫ := by
    rw [PowerMarginDual.coord,real_inner_comm,A.T.ha]
  rw [C.delivered k.isLt.le]
  simp_rw [he]
  let a := fun b => ⟪A.T.a k t,vec (C.remain b t k)⟫
  have hi : (fun b => ⟪A.T.a k t,vec (C.Y b t)⟫ - ⟪A.T.a k t,vec (C.remain b t k)⟫) =
      s • ((fun b => ⟪quad (A.f k t),vec (C.Y b t)⟫) -
        (fun b => ⟪quad (A.g k t),vec (C.Y b t)⟫)) - a := by
    funext b
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact congrArg (· - a b) (by rw [A.second,real_inner_smul_left,inner_sub_left])
  rw [hi,map_sub,map_smul,map_sub,C.recover,C.recover,sub_right_comm,sub_self,zero_sub,norm_neg]
  apply le_of_sq_le_sq _ (by positivity)
  refine (contraction _).trans ?_
  exact (expect_le_expect (g:=fun _ => (40*‖A.S.cool k t‖)^2) fun b _ =>
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (C.low b k t) 2).trans_eq
      (Fintype.expect_const _)

end Cargo

end LongTails.Proofs.PowerMarginArray
