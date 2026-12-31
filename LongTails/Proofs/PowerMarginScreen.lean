import LongTails.Proofs.PowerMarginAccount

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

namespace Screen

variable (P : Screen n V) (S : Shelf F V)

noncomputable def step (i : Fin n) (t : Tape n) := loss (P.P t) i

noncomputable def hot (S : Shelf F V) (i : Fin n) := draw S (P.step i)

noncomputable def sumHot (S : Shelf F V) := ∑ i, P.hot S i

omit [FiniteDimensional ℝ V] in
lemma past (k : ℕ) (hk : k ≤ n) : Past k (fun t => P.P t k) := by
  cases k with
  | zero => intro t u _; exact (P.first _).trans (P.first _).symm
  | succ k => exact (P.known ⟨k,hk⟩).mono (Nat.le_succ _)

lemma step_past (i : Fin n) : Past i (P.step i) := by
  intro t u he
  have hh : P.P t i = P.P u i := P.past _ i.isLt.le _ _ he
  have hj : P.P t (i.val+1) = P.P u (i.val+1) := P.known _ _ _ he
  simp only [step,loss,proj,hh,hj]

omit [MeasurableSpace E] [BorelSpace E] in
lemma hot_past (i : Fin n) : Past i (P.hot S i) :=
  draw_past S (P.step_past i)

lemma hot_nice (i : Fin n) : Nice (P.hot S i) := draw_nice S _

lemma sum_nice : Nice (P.sumHot S) := Nice.sum _ fun _ _ => P.hot_nice S _

omit [MeasurableSpace E] [BorelSpace E] in
lemma formula (t : Tape n) (x : E) :
    P.sumHot S t x = latent S x - proj (P.P t) n (latent S x) := by
  simp only [sumHot,Finset.sum_apply,hot,draw,applyOp,step]
  rw [PowerMarginDrops.total]
  congr 1
  exact Submodule.starProjection_eq_self_iff.mpr (by rw [P.first]; trivial)

lemma bound : Checked (fun i => pack F (P.hot S i)) ‖pack F (P.sumHot S)‖ := by
  intro u hu
  have he : combine u (fun i => pack F (P.hot S i)) = pack F (PowerMarginBlocks.mix u (P.hot S)) :=
    (PowerMarginBlocks.pack_mix F (P.hot_nice S) u).symm
  rw [he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [square F (PowerMarginBlocks.nice_mix (P.hot_nice S) u),square F (P.sum_nice S)]
  apply sum_le_sum
  intro t _
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (sq_nonneg _))
    (weighted F ((P.sum_nice S t).integrable_norm_pow' (p:=2))
      n le_rfl t) (ae_of_all _ fun x => ?_)
  apply mul_le_mul_of_nonneg_left _ (present F n le_rfl t x).le
  have hz := PowerMarginDrops.sign (P.mono t) n (P.sumHot S t x) u hu
  have ha (i : Fin n) :
      loss (P.P t) i (P.sumHot S t x) = P.hot S i t x := by
    rw [P.formula S,loss,LinearMap.sub_apply,map_sub,map_sub,
      earlier (P.mono t) i.isLt.le,earlier (P.mono t) i.isLt,sub_sub_sub_cancel_right]
    rfl
  simp only [ha,one_mul] at hz
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [PowerMarginBlocks.mix,combine,Finset.sum_apply,Pi.smul_apply] using hz) 2

end Screen
end LongTails.Proofs.PowerMarginReport
open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

namespace Screen

variable (P : Screen n V) (S : Shelf F V)

lemma trace_bound (t : Tape n) :
    (∑ i, ∑ j, ⟪P.step i t (basis V j),basis V j⟫) = (finrank ℝ (P.P t n)ᗮ : ℝ) := by
  rw [sum_comm,← PowerMarginPacking.trace]
  apply sum_congr rfl
  intro j _
  simp only [step,← sum_inner,PowerMarginDrops.total]
  have he : proj (P.P t) 0 (basis V j) = basis V j :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [P.first]; trivial)
  rw [he]
  let x := basis V j
  have h : ((P.P t n)ᗮ).starProjection x = x - proj (P.P t) n x :=
    Submodule.starProjection_orthogonal_val _
  change ⟪x - proj (P.P t) n x,x⟫ = ‖((P.P t n)ᗮ).starProjection x‖^2
  rw [← h,← real_inner_self_eq_norm_sq,Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.inner_starProjection_left_eq_right ((P.P t n)ᗮ) x
    (((P.P t n)ᗮ).starProjection x)]
  rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

variable {r : ℝ}

lemma amount (hk : ∀ t, (finrank ℝ (P.P t n)ᗮ : ℝ) ≤ r) :
    (∑ i : Fin n, ∑ t, weight F i t * (∑ j, ⟪P.step i t (basis V j),basis V j⟫)) ≤ r := by
  have hh (i : Fin n) : Past i (fun t => ∑ j, ⟪P.step i t (basis V j),basis V j⟫) := by
    intro t u he
    dsimp only
    rw [P.step_past _ _ _ he]
  simp_rw [fun i : Fin n => (PowerMarginSignal.rates (F:=F) i.isLt.le (hh i)).symm]
  rw [sum_comm]
  simp_rw [← mul_sum,P.trace_bound]
  exact (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hk t)
    (alive F n le_rfl t).le).trans_eq (by rw [← sum_mul,mass_one F n le_rfl,one_mul])

lemma energy :
    ‖pack F (P.sumHot S)‖^2 =
      ∑ i, ⟪pack F (fun _ => latent S),pack F (P.hot S i)⟫ := by
  rw [← inner_sum,← sum_pack F _ (fun i _ => P.hot_nice S i)]
  change _ = ⟪_,pack F (P.sumHot S)⟫
  rw [square F (P.sum_nice S),PowerMarginFibre.inner F
    (show Nice (fun _ => latent S) from fun _ => prior S) (P.sum_nice S)]
  apply sum_congr rfl
  intro t _
  apply integral_congr_ae
  filter_upwards [] with x
  rw [P.formula,← real_inner_self_eq_norm_sq,inner_sub_left]
  have he : ⟪proj (P.P t) n (latent S x),latent S x - proj (P.P t) n (latent S x)⟫ = 0 := by
    rw [PowerMarginDrops.symm,map_sub,nested (P.mono t) le_rfl,sub_self,inner_zero_right]
  rw [he,sub_zero]

end Screen
end LongTails.Proofs.PowerMarginReport
