import LongTails.Proofs.PowerMarginScreen
import LongTails.Proofs.PowerMarginCouple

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

variable (A : Shift S) (P : Screen n V)

omit [BorelSpace E] [FiniteDimensional ℝ V] in
lemma dot_int {a b : E → V} (ha : MemLp a 2 (stdGaussian E)) (hb : MemLp b 2 (stdGaussian E)) :
    Integrable (fun x => ⟪a x,b x⟫) (stdGaussian E) :=
  (ha.norm.integrable_mul hb.norm).mono'
    (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable) (ae_of_all _ fun _ => norm_inner_le_norm _ _)

lemma ledger (i : Fin n) :
    ⟪pack F (fun _ => latent S),pack F (P.hot S i)⟫ =
      (∑ t, weight F i t * (∑ j, ⟪P.step i t (basis V j),basis V j⟫)) +
      ⟪pack F (A.accum P i),pack F (P.hot S i)⟫ := by
  have hp : Past i (fun _ : Tape n => latent S) := fun _ _ _ => rfl
  rw [inner_at F i.isLt.le (show Nice (fun _ => latent S) from fun _ => prior S)
    (P.hot_nice S i) hp (P.hot_past S i),
    inner_at F i.isLt.le (A.nice P i) (P.hot_nice S i) (A.past_prefix P _) (P.hot_past S i),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [← sub_eq_iff_eq_add,← integral_sub
    (weighted F (dot_int (prior S) (P.hot_nice S i t)) _ i.isLt.le t)
    (weighted F (dot_int (A.nice P i t) (P.hot_nice S i t)) _ i.isLt.le t),
    ← dual S i.isLt.le t (A.center _ _) (A.center_id i t) (P.step i t)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hv : P.hot S i t x ∈ P.P t i :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (P.mono t (Nat.le_succ _) (Submodule.starProjection_apply_mem _ _))
  rw [← mul_sub,A.exchange P i.isLt.le t x hv]
  rfl

lemma lost {l : ℕ} {L r : ℝ} (hl : n ≤ 2^l)
    (hr : ∀ t, (finrank ℝ (P.P t n)ᗮ : ℝ) ≤ r)
    (ha : Checked (fun i => pack F (A.gain P i)) L) :
    ‖pack F (P.sumHot S)‖ ≤ √r + l * L := by
  have ht := rectangle ha (P.bound S) (fun _ => 1) (by intro; norm_num)
  have hx (p : Fin n × Fin n) (_ : p ∈ univ) := p.1.isLt.trans_le hl
  have hy (p : Fin n × Fin n) (_ : p ∈ univ) := p.2.isLt.trans_le hl
  have hh := strict ht l hx hy
  have he := P.energy S
  simp_rw [A.ledger P,A.packed P,upto,sum_inner] at he
  rw [sum_add_distrib] at he
  simp only [Fintype.sum_prod_type,one_mul] at hh
  rw [sum_comm] at hh
  have hc : ‖pack F (P.sumHot S)‖^2 ≤ r + l * (L * ‖pack F (P.sumHot S)‖) := by
    rw [he]
    refine add_le_add (P.amount hr) (le_trans (le_of_eq ?_) hh)
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp
  have hg := ha.nonneg
  by_contra! h
  have hn : √r < ‖pack F (P.sumHot S)‖ - (l:ℝ)*L := by linarith
  have hs := (Real.sqrt_lt' ((sqrt_nonneg _).trans_lt hn)).mp hn
  nlinarith [mul_nonneg (show (0:ℝ) ≤ l*L by positivity) ((sqrt_nonneg r).trans hn.le)]

end Shift
end LongTails.Proofs.PowerMarginReport
