import LongTails.Proofs.PowerMarginBlend

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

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
open Set


noncomputable def piece (F : Forest n E) (k : Fin n) (t : Tape n) (x : E) :=
  polarity (t k) * raw F.m (F.gap k t x)

noncomputable def portion (F : Forest n E) (s : ℝ) (k : Fin n) (t : Tape n) (x : E) :=
  F.m.δ * (polarity (t k)*bend s (F.gap k t x))

noncomputable def fee (F : Forest n E) (s : ℝ) (k : Fin n) (t : Tape n) :=
  PowerMarginMellin.density F.m.a (F.m.γ^2) s * record F (portion F s) k t

lemma interchange (ha : 0 < F.m.a) (k : Fin n) (t : Tape n) :
    IntegrableOn (fun s => fee F s k t) (Ioi 0) ∧
    (∫ s in Ioi 0, fee F s k t) = Gamma F.m.a * record F (piece F) k t := by
  let L (x : E) := F.likelihood n t x * (F.m.δ * polarity (t k))
  let f (s : ℝ) (x : E) :=
    (PowerMarginMellin.density F.m.a (F.m.γ^2) s * bend s (F.gap k t x)) * L x
  have hl : Integrable L (stdGaussian E) :=
    ((F.post n le_rfl t).int.mul_const (F.m.δ * polarity (t k)))
  have hi : Integrable (fun z : ℝ × E => f z.1 z.2)
      ((volume.restrict (Ioi 0)).prod (stdGaussian E)) := by
    have hc : Continuous (F.likelihood n t) := continuous_iff_continuousAt.mpr fun x =>
      (F.derivative _ le_rfl _ x).continuousAt
    refine ((major_int F.m ha).mul_prod hl).mono ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold f L bend PowerMarginMellin.density Forest.gap
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with z hz
    simp only [f,Real.norm_eq_abs,abs_mul _ (L _)]
    exact mul_le_mul_of_nonneg_right ((cover_bend F.m (mem_Ioi.mp hz) _).trans
      (le_abs_self _)) (abs_nonneg _)
  have hf (s : ℝ) : fee F s k t = ∫ x, f s x ∂stdGaussian E := by
    rw [fee,record,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    unfold f L portion; ring
  simp_rw [hf]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,record,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold f L piece
  dsimp only
  rw [integral_mul_const,decompose ha F.m.hγ,raw]
  ring

omit [BorelSpace E] in
lemma express (hs : 0 < r) (F : Forest n E) (k : Fin n) (t : Tape n) :
    record F (cost F (aperture r)) k t =
      capGain F.m (aperture r) * record F (portion F r) k t := by
  have hh : (aperture r)⁻¹^2 = r := by rw [aperture,inv_inv,sq_sqrt hs.le]
  unfold record cost portion
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hh]; ring

end LongTails.Proofs.PowerMarginBand
open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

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
open Set


lemma aggregate (ha : 0 < F.m.a) (a : Fin n → Fin n → Tape n → ℝ) (u : ℕ → ℝ) :
    (∫ s in Ioi 0, tally (fee F s) a u) = Gamma F.m.a * tally (record F (piece F)) a u := by
  let v (k : Fin n) (t : Tape n) := (combine u fun i => a k i t)^2
  have hi (k : Fin n) (t : Tape n) (_ : t ∈ Finset.univ) :=
    (interchange ha k t).1.mul_const (v k t)
  have hj (k : Fin n) (_ : k ∈ Finset.univ) := integrable_finsetSum _ (hi k)
  unfold tally
  rw [integral_finsetSum _ hj,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (hi k),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [integral_mul_const,(interchange ha k t).2,mul_assoc]

omit [BorelSpace E] in
lemma gross (F : Forest n E) (hs : 0 < r)
    (a : Fin n → Fin n → Tape n → ℝ) (u : ℕ → ℝ) :
    capGain F.m (aperture r) * tally (fee F r) a u =
      PowerMarginMellin.density F.m.a (F.m.γ^2) r *
        tally (record F (cost F (aperture r))) a u := by
  unfold tally fee
  simp_rw [express hs,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {m : ℕ} {u : ℕ → ℝ} {Z}

lemma Control.melt (hc : Control Z D l h K B Q) (H : Layer S h)
    (ha : 0 < F.m.a) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hu : Test u) :
    |tally (record F (piece F)) (tap S h D) u| ≤
      exp 4*(m+2)*((m+1)*(slack l m K B*Q^2)) := by
  have hg := Gamma_pos_of_pos ha
  apply le_of_mul_le_mul_left _ hg
  rw [← abs_of_pos hg,← abs_mul,← aggregate ha,abs_of_pos hg]
  obtain ⟨hi,he⟩ := purse_int F.m ha m
  let C := (m+1:ℝ)*(slack l m K B*Q^2)
  have hx : Gamma F.m.a * (exp 4*(m+2)*C) = (∫ s in Ioi 0, purse F.m m s * C) := by
    rw [integral_mul_const,he]; ring
  rw [hx]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hi.mul_const C) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' := mem_Ioi.mp hs
  have hw : 0 < aperture s := by unfold aperture; positivity
  have hp : 0 < capGain F.m (aperture s) := by unfold capGain PowerMarginKernel.gain; positivity
  have hd : 0 ≤ PowerMarginMellin.density F.m.a (F.m.γ^2) s := by
    unfold PowerMarginMellin.density; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,gross F hs',abs_mul,abs_of_nonneg hd,abs_of_pos hp,←mul_assoc]
  exact mul_le_mul (purse_bound F.m hm hs') (hc.full H hw hm hu)
    (abs_nonneg _) (hd.trans (purse_bound F.m hm hs'))

end LongTails.Proofs.PowerMarginBand
