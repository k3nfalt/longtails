import LongTails.Proofs.PowerMarginTensor

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLimits

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

open PowerMarginBand PowerMarginDual PowerMarginSpin.Auxiliary
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  (T : Shelf F U) {d : Fin n → Tape n → U}

open PowerMarginOverhang PowerMarginPacking PowerMarginDrift
variable {m : ℕ} {Y : Tape n → V →ₗ[ℝ] V}

lemma size (S : Shelf F V) (t : Tape n) :
    finrank ℝ (S.space t n)ᗮ ≤ 2*n := by
  let f (p : Bool × Fin n) := if p.1 then S.a p.2 t else S.w p.2 t
  have hm := Submodule.orthogonal_le (S.larger t n)
  rw [Submodule.orthogonal_orthogonal] at hm
  have hh : S.known n t ≤ Submodule.span ℝ (Set.range f) := by
    apply Submodule.span_mono
    rintro x ⟨i,_,rfl|rfl⟩
    · exact ⟨(true,i),rfl⟩
    exact ⟨(false,i),rfl⟩
  apply (Submodule.finrank_mono (hm.trans hh)).trans
  simpa using! (finrank_range_le_card (R:=ℝ) f)

lemma prepared (S : Shelf F V) (hy : ∀ t, (Y t).IsSymmetric) (hp : Frozen S Y) :
    Ready S (PowerMarginOverhang.wave S Y) := by
  refine ⟨history S hy hp,fun i t x => contained (S.nested t) le_rfl x,?_⟩
  intro i t x y
  simp only [PowerMarginOverhang.wave,PowerMarginDrops.pulse,LinearMap.sub_apply,
    LinearMap.comp_apply,inner_sub_left,inner_sub_right]
  congr 1 <;> rw [PowerMarginDrops.symm,hy t,←PowerMarginDrops.symm (S.space t) _ x]

noncomputable def unitCost (M : Model) (h : ℝ) (m : ℕ) :=
  (price M h)^2*(5+32*m)

noncomputable def mass (M : Model) (h : ℝ) (m n : ℕ) := n * unitCost M h m

lemma local_size (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (i : Fin n) :
    ‖strike S i‖^2 ≤ unitCost F.m h m := by
  have h' : 2*h^2 ≤ 4 := by nlinarith [H.hh,H.hh']
  refine (S.variance_bound i (by positivity) h' (H.span i) hm).trans ?_
  unfold unitCost price
  nlinarith [show 0 ≤ h^2*F.m.δ^2*(5+32*m) by positivity]

lemma limited (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) :
    (∑ t, weight F n t * finrank ℝ (S.space t n)ᗮ) ≤ 2 * mass F.m h m n := by
  have hh := S.removed (r:=(price F.m h)^2)
    (fun i t => pow_le_pow_left₀ (norm_nonneg _) (H.cost i t) 2) (local_size H hm)
  refine hh.trans ?_
  have he : price F.m h ^ 2 ≤ unitCost F.m h m := by
    unfold unitCost
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  unfold mass
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

noncomputable def room (S : Shelf F V) (Y : Tape n → V →ₗ[ℝ] V) (t : Tape n) :=
  (S.space t n)ᗮ ⊔ Submodule.map (Y t) (S.space t n)ᗮ

lemma capacity (S : Shelf F V) (Y : Tape n → V →ₗ[ℝ] V) (t : Tape n) :
    (finrank ℝ (room S Y t) : ℝ) ≤ 4*n := by
  have hh := (PowerMarginOverhang.dim (S.space t n)ᗮ (Y t)).trans
    (Nat.mul_le_mul_left 2 (size S t))
  rw [←mul_assoc] at hh
  exact_mod_cast hh

lemma amount (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ)
    (Y : Tape n → V →ₗ[ℝ] V) :
    (∑ t, weight F n t * finrank ℝ (room S Y t)) ≤ 4 * mass F.m h m n := by
  have hh := mul_le_mul_of_nonneg_left (limited H hm) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum,← mul_assoc] at hh
  refine le_trans ?_ (hh.trans_eq (by ring))
  apply sum_le_sum
  intro t _
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast PowerMarginOverhang.dim _ (Y t))
    (alive F n le_rfl t).le

end LongTails.Proofs.PowerMarginLimits
