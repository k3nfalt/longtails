import LongTails.Proofs.PowerMarginSigns
import LongTails.Proofs.PowerMarginBlocks

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginSigns

open PowerMarginHash PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginBlocks PowerMarginTriangle PowerMarginReserve

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n d : ℕ} {F : Forest n E}

lemma energy {f : Tape n → E → Space d} (hf : Nice f)
    {g : Bits d → Tape n → E → ℝ} (hg : ∀ s, Nice (g s))
    (he : ∀ t x, f t x = decode d (fun s => g s t x)) :
    ‖pack F f‖^2 ≤ 𝔼 s, ‖pack F (g s)‖^2 := by
  rw [square F hf]
  simp_rw [fun s => square F (hg s)]
  rw [expect_sum_comm]
  apply sum_le_sum
  intro t _
  have hi (s : Bits d) (_ : s ∈ univ) :=
    weighted F (((hg s t).integrable_norm_pow' (p:=2))) n le_rfl t
  rw [Fintype.expect_eq_sum_div_card,←integral_finsetSum _ hi,←integral_div]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (sq_nonneg _))
    ((integrable_finsetSum _ hi).div_const _) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [he,← mul_sum, mul_div_assoc]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [← Fintype.expect_eq_sum_div_card]
  exact mul_le_mul_of_nonneg_left (contraction _) (present F _ le_rfl _ _).le

lemma signed {f : Fin n → Tape n → E → Space d} (hf : ∀ i, Nice (f i))
    {g : Bits d → Fin n → Tape n → E → ℝ} (hg : ∀ s i, Nice (g s i))
    (he : ∀ i t x, f i t x = decode d (fun s => g s i t x))
    {L : ℝ} (hl : 0 ≤ L) (hc : ∀ s, Checked (fun i => pack F (g s i)) L) :
    Checked (fun i => pack F (f i)) L := by
  intro u hu
  apply le_of_sq_le_sq _ hl
  rw [← pack_mix F hf]
  have hh (t : Tape n) (x : E) : mix u f t x = decode d (fun s => mix u (g s) t x) := by
    have hx : (fun s => mix u (g s) t x) =
        ∑ i : Fin n, u i • (fun s => g s i t x) := by
      funext s
      simp only [mix,Finset.sum_apply,Pi.smul_apply]
    rw [hx,map_sum]
    simp only [mix,Finset.sum_apply,Pi.smul_apply,he,map_smul]
  refine (energy (F:=F) (nice_mix hf u) (fun s => nice_mix (hg s) u) hh).trans ?_
  refine (expect_le_expect (g:=fun _ => L^2) (s:=univ) fun s _ => ?_).trans_eq
    (Fintype.expect_const _)
  rw [pack_mix F (hg s)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc s _ hu) 2

end LongTails.Proofs.PowerMarginSigns
