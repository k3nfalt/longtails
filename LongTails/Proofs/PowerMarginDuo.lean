import LongTails.Proofs.PowerMarginArray
import LongTails.Proofs.PowerMarginTwins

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

structure Duo (F : Forest n E) (ι : Type) [Fintype ι] (h s : ℝ) where
  S : Shelf F (Vec ι)
  T : Shelf F (Mat ι)
  Z : Auxiliary S
  f : Fin n → Tape n → Vec ι
  g : Fin n → Tape n → Vec ι
  hf : ∀ k t, ‖f k t‖ ≤ 1
  hg : ∀ k t, ‖g k t‖ ≤ 1
  first : ∀ k t, S.a k t = s • (f k t-g k t)
  second : ∀ k t, T.a k t = s • (quad (f k t)-quad (g k t))
  extra : ∀ k t, S.w k t = price F.m h • ((1/2:ℝ) • (f k t+g k t))
  hs : 0 < s
  hs' : s ≤ h^2
  hh : 0 < h
  hh' : h ≤ 1
  hγ : F.m.γ ≤ 2
  hδ : price F.m h ≤ 1

namespace Duo

variable (A : Duo F ι h s) {Y : Tape n → Op ι}

include A in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pos : 0 < price F.m h := by
  have := F.m.hδ
  have := A.hh
  unfold price
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma layer : Layer A.S h := by
  refine ⟨A.hh,A.hh',A.hγ,A.hδ,?_,?_⟩
  · intro k t
    rw [A.extra,norm_smul,Real.norm_eq_abs,abs_of_pos A.pos,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    apply mul_le_of_le_one_right A.pos.le
    linarith [norm_add_le (A.f k t) (A.g k t),A.hf k t,A.hg k t]
  intro k t
  rw [A.first,norm_smul,Real.norm_eq_abs,abs_of_pos A.hs]
  calc
    _ ≤ s * 2 := by
      apply mul_le_mul_of_nonneg_left _ A.hs.le
      linarith [norm_sub_le (A.f k t) (A.g k t),A.hf k t,A.hg k t]
    _ ≤ _ := by linarith [A.hs']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma identity (k : Fin n) (t : Tape n) (D : Op ι) (hd : D.IsSymmetric) :
    ⟪A.T.a k t,vec D⟫ = 2*⟪A.S.a k t,D ((1/2:ℝ) • (A.f k t+A.g k t))⟫ := by
  simp only [A.first,A.second,real_inner_smul_left,inner_sub_left,apply_vec,map_smul,map_add,
    real_inner_smul_right,inner_add_right]
  rw [← hd (A.f k t) (A.g k t),real_inner_comm (A.g k t) (D (A.f k t))]
  ring

omit [BorelSpace E] in
lemma arm_eq (k : Fin n) (t : Tape n) :
    Strip.arm (S:=A.S) (h:=h) k t =
      proj (A.S.space t) k ((1/2:ℝ) • (A.f k t + A.g k t)) := by
  rw [Strip.arm,A.extra,map_smul,inv_smul_smul₀ A.pos.ne']

lemma twins (hy : ∀ t, (Y t).IsSymmetric) (hp : Frozen A.S Y) :
    Twins A.T A.S h (fun i t => vec (wave A.S Y i t)) (wave A.S Y) := by
  have hr := prepared A.S hy hp
  refine ⟨fun i t u he => congrArg vec (hr.past i t u he),fun _ _ _ => pair _ _,?_⟩
  intro k i t
  rw [reach,tap]
  split
  · rename_i hk
    rw [A.identity _ _ _ (hr.sym i t),A.arm_eq,Shelf.cool,PowerMarginDrops.symm]
    unfold wave
    rw [contained (A.S.nested t) (show k.val ≤ i.val from hk),
      PowerMarginDrops.image (A.S.nested t) (show k.val ≤ i.val from hk)]
  ring

end Duo

end LongTails.Proofs.PowerMarginArray
