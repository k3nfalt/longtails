import LongTails.Proofs.PowerMarginDebits

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

namespace Shift

variable (A : Shift S) (P : Screen n V) {q : Tape n → V}

omit [FiniteDimensional ℝ V] in
lemma tiny (F : Forest n E) (hq : ∀ t, ‖q t‖ ≤ 1) :
    ‖pack F (fun t _ => q t)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,square F (show Nice (fun t _ => q t) from fun _ => memLp_const _)]
  refine le_trans (sum_le_sum ?_) (mass_one F n le_rfl).le
  intro t _
  rw [integral_mul_const]
  exact mul_le_of_le_one_right (alive F n le_rfl t).le
    (pow_le_one₀ (norm_nonneg _) (hq t))

lemma close (q : Tape n → V) :
    ⟪pack F (fun _ => latent S),pack F (fun t _ => q t)⟫ =
      ⟪pack F (P.sumHot S),pack F (fun t _ => q t)⟫ +
      ⟪pack F (A.accum P n),pack F (fun t _ => proj (P.P t) n (q t))⟫ := by
  let y := fun t => proj (P.P t) n (q t)
  have hi : Nice (fun t (_ : E) => q t) := fun _ => memLp_const _
  have hj : Nice (fun t (_ : E) => y t) := fun _ => memLp_const _
  rw [PowerMarginFibre.inner F (show Nice (fun _ => latent S) from fun _ => prior S) hi,
    PowerMarginFibre.inner F (P.sum_nice S) hi,PowerMarginFibre.inner F (A.nice P n) hj,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have hz := constant (F:=F) le_rfl t (A.center n t) (y t)
  rw [← sub_eq_iff_eq_add',← sub_eq_zero,← integral_sub
    (weighted F (dot_int (prior S) (hi t)) _ le_rfl t)
    (weighted F (dot_int (P.sum_nice S t) (hi t)) _ le_rfl t)]
  erw [← integral_sub (Integrable.sub (weighted F (dot_int (prior S) (hi t)) _ le_rfl t)
      (weighted F (dot_int (P.sum_nice S t) (hi t)) _ le_rfl t))
      (weighted F (dot_int (A.nice P n t) (hj t)) _ le_rfl t)]
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [Pi.sub_apply]
  have hv : y t ∈ P.P t n := Submodule.starProjection_apply_mem _ _
  rw [← mul_sub,← mul_sub,P.formula,inner_sub_left,sub_sub_cancel,
    PowerMarginDrops.symm]
  exact congrArg (_ * ·) (A.exchange P le_rfl t x hv)

lemma align {l : ℕ} {L r : ℝ} (hl : n ≤ 2^l)
    (hr : ∀ t, (finrank ℝ (P.P t n)ᗮ : ℝ) ≤ r)
    (ha : Checked (fun i => pack F (A.gain P i)) L) (hq : ∀ t, ‖q t‖ ≤ 1) :
    |∑ t, ∫ x, F.likelihood n t x * ⟪latent S x,q t⟫ ∂stdGaussian E| ≤
      √r + (l+1)*L := by
  have ht : ‖pack F (A.accum P n)‖ ≤ L := by
    rw [A.packed]
    simpa only [upto,combine,Fin.isLt,ite_true,one_smul] using
      ha (fun _ => 1) (by intro; norm_num)
  rw [← PowerMarginFibre.inner F (f:=fun _ => latent S) (g:=fun t _ => q t)
    (fun _ => prior S) (fun _ => memLp_const _),A.close P q]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (tiny F hq)).trans
      (A.lost P hl hr ha)))
    ((abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (tiny F
      (q:=fun t => proj (P.P t) n (q t)) (fun t =>
        (PowerMarginDrops.small _ _ _).trans (hq t)))).trans ht))).trans_eq (by ring))

end Shift
end LongTails.Proofs.PowerMarginReport
