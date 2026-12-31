import LongTails.Proofs.PowerMarginLamp
import LongTails.Proofs.PowerMarginAxle

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLamp.Lamp

open PowerMarginWalk PowerMarginShine PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E}
  (L : Lamp n E V) (F : Forest n E)

noncomputable def strip (i : Fin n) (t : Tape n) := columns (beam (L.v i t)).toContinuousLinearMap

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma unit (i : Fin n) (t : Tape n) : ‖L.strip i t‖^2 ≤ 1 := by
  let w := L.v i t
  have hv : ‖w‖ ≤ 1 := L.hv' i t
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ j, ‖beam w (basis V j)‖^2) ≤ _
  simp only [run,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← sum_mul,
    (basis V).sum_sq_inner_left]
  have hh := pow_le_one₀ (norm_nonneg _) hv (n:=2)
  exact (mul_le_of_le_one_left (sq_nonneg _) hh).trans hh

noncomputable def cord := PowerMarginWeave.gauge (L.center F)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma cord_eq (i : Fin n) (t : Tape n) (x : E) :
    L.cord F i t x = L.amp F i t x • L.strip i t := by
  apply PiLp.ext
  intro j
  rfl

lemma decent (i : Fin n) : Nice (L.cord F i) := fun t => (L.center_stable F i t).cols

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma seen (i : Fin n) : Past (i.val+1) (L.cord F i) := by
  intro t u h
  funext x
  have he := h.mono (Nat.le_succ _)
  rw [cord_eq,cord_eq,amp,amp,strip,strip,L.hv _ _ _ he,L.hb _ _ _ he,h i (by omega),
    (F.trial x).known _ _ _ he]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma balance (i : Fin n) (x : E) {g : Tape n → Stack V} (hg : Past i g) :
    ∑ t, F.likelihood (i.val+1) t x * ⟪L.cord F i t x,g t⟫ = 0 := by
  let T := F.trial x
  let a := fun t z => State.rise (T.p i t true) (L.b i t x) z * ⟪L.strip i t,g t⟫
  have ha : Past i a := by
    intro t u h
    unfold a strip
    rw [hg _ _ h,L.hv _ _ _ h,L.hb _ _ _ h,T.known _ _ _ h]
  simp_rw [cord_eq,real_inner_smul_left]
  change ∑ t, T.mass (i.val+1) t * a t (t i) = 0
  rw [T.mean i a ha]
  apply sum_eq_zero
  intro t _
  have ht : T.p i t false = 1-T.p i t true := by linarith [T.sum i t]
  simp only [a,State.rise,ht,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma cross (i j : Fin n) (h : j < i) :
    ⟪pack F (L.cord F i),pack F (L.cord F j)⟫ = 0 := by
  have hp := (L.seen F j).mono (show j.val+1 ≤ i.val from h)
  rw [inner_at F i.isLt (L.decent F i) (L.decent F j) (L.seen F i)
    (hp.mono (Nat.le_succ _))]
  have hi t (_ : t ∈ univ) : Integrable (fun x =>
      F.likelihood (i.val+1) t x * ⟪L.cord F i t x,L.cord F j t x⟫) (stdGaussian E) := by
    have hi := L.decent F i t
    have hj := L.decent F j t
    exact weighted F ((hi.norm.integrable_mul hj.norm).mono'
      (hi.aestronglyMeasurable.inner hj.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)) _ i.isLt _
  rw [← integral_finsetSum _ hi]
  have he (x : E) : ∑ t, F.likelihood (i.val+1) t x *
      ⟪L.cord F i t x,L.cord F j t x⟫ = 0 :=
    L.balance F i x (g:=fun t => L.cord F j t x) (fun t u h => congrFun (hp t u h) x)
  simp only [he,integral_zero]

lemma beacon {C : ℝ} (hc : ∀ (i : Fin n) t,
    (∫ x, F.likelihood i t x * (L.b i t x)^2 ∂stdGaussian E) ≤ C * weight F i t) :
    Checked (fun i => pack F (L.cord F i)) (√(n*C)) := by
  refine separated _ C ?_ (L.cross F)
  intro i
  rw [← real_inner_self_eq_norm_sq,inner_at F i.isLt (L.decent F i) (L.decent F i)
    (L.seen F i) (L.seen F i)]
  let q := fun t x => (L.b i t x)^2
  have hq t : Integrable (q t) (stdGaussian E) := by
    refine Integrable.of_bound ((L.hc i t).pow 2).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    unfold q; rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (L.hb' i t x)
  have hp : Past i q := by intro t u h; unfold q; rw [L.hb _ _ _ h]
  have he := (early F i.isLt hq (hp.mono (Nat.le_succ _))).symm.trans
    (early F i.isLt.le hq hp)
  refine le_trans ?_ (he.le.trans ((sum_le_sum (fun t _ => hc i t)).trans_eq ?_))
  · apply sum_le_sum
    intro t _
    simp only [real_inner_self_eq_norm_sq]
    refine integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (present F _ i.isLt t x).le (sq_nonneg _)) (weighted F (hq t) _ i.isLt t)
      (ae_of_all _ fun x => ?_)
    dsimp only
    rw [cord_eq,norm_smul,mul_pow,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (present F _ i.isLt t x).le
    exact (mul_le_of_le_one_right (sq_nonneg _) (L.unit i t)).trans
      ((pow_le_pow_left₀ (abs_nonneg _) (L.strength F i t x) 2).trans_eq (sq_abs _))
  rw [← mul_sum,mass_one F _ i.isLt.le,mul_one]

end LongTails.Proofs.PowerMarginLamp.Lamp
