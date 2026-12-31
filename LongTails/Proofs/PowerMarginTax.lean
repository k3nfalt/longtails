import LongTails.Proofs.PowerMarginSpill

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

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

omit [BorelSpace E] in
lemma leak_mild (S : Shelf F V) (k : Fin n) (t : Tape n) : Mild (leak S k t) := by
  have hm := (mag_mild F.m).comp (show Continuous (F.gap k t) by unfold Forest.gap; fun_prop)
  unfold leak
  simp only [sq]
  exact (Mild.const _).add ((Mild.const _).mul (hm.mul hm))

omit [BorelSpace E] in
lemma leak_past (S : Shelf F V) (k : Fin n) : Past k (leak S k) := by
  intro t u he
  funext x
  unfold leak Forest.gap
  rw [S.cool_known k _ _ he,F.hv k _ _ he,F.hb k _ _ he]

variable {m : ℕ}

lemma Layer.hazard (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ)
    (k : Fin n) (t : Tape n) :
    (∫ x, F.likelihood k t x * leak S k t x ∂stdGaussian E) ≤
      F.m.δ^2*(11+32*m)*weight F k t := by
  have hx : ‖S.cool k t‖ ≤ 4 := (H.length _ _).trans (by nlinarith [H.hh,H.hh'])
  let p := F.post k k.isLt.le t
  let a (x : E) := ‖S.cool k t‖ * mag F.m (F.gap k t x)^2
  have hh : (∫ x, a x * p.f x ∂stdGaussian E) ≤ F.m.δ^2*(5+32*m)*weight F k t := by
    rcases (norm_nonneg (S.cool k t)).eq_or_lt with hz|hp
    · have hw := alive F k k.isLt.le t
      simp only [a,← hz,zero_mul,integral_zero]
      positivity
    exact p.hazard F.m hp hx (F.b k t) hm (Or.inr (S.slope k t hp))
  have hg := (mag_mild F.m).comp (show Continuous (F.gap k t) by unfold Forest.gap; fun_prop)
  have hi : Integrable a (stdGaussian E) := by
    unfold a
    simp only [sq]
    exact ((Mild.const _).mul (hg.mul hg)).int
  have hl : Integrable (F.likelihood k t) (stdGaussian E) := p.int
  change (∫ x, F.likelihood k t x * (6*F.m.δ^2 + a x) ∂stdGaussian E) ≤ _
  simp_rw [mul_add (F.likelihood k t _)]
  rw [integral_add (hl.mul_const _) (weighted F hi k k.isLt.le t),integral_mul_const]
  simp_rw [mul_comm (a _) (p.f _)] at hh
  change weight F k t * _ + (∫ x, p.f x * a x ∂stdGaussian E) ≤ _
  linarith only [hh]

lemma Layer.tax (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) :
    (∑ k, ∑ t, ∫ x, F.likelihood n t x * leak S k t x ∂stdGaussian E) ≤
      n * (F.m.δ^2*(11+32*m)) := by
  calc
    _ ≤ ∑ _k : Fin n, F.m.δ^2*(11+32*m) := by
      apply sum_le_sum
      intro k _
      rw [early F k.isLt.le (fun t => (leak_mild S k t).int) (leak_past S k)]
      refine (sum_le_sum (fun t _ => H.hazard hm k t)).trans_eq ?_
      rw [← mul_sum,mass_one F k k.isLt.le,mul_one]
    _ = _ := by simp

noncomputable def record (F : Forest n E) (g : Fin n → Tape n → E → ℝ)
    (k : Fin n) (t : Tape n) := ∫ x, F.likelihood n t x * g k t x ∂stdGaussian E

variable {g f : Fin n → Tape n → E → ℝ} {u : ℕ → ℝ} {C : ℝ}

lemma Layer.diff (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hf : ∀ t, Family (fun i => D i t) B) (hu : Test u)
    (hi : ∀ k t, Mild (g k t)) (hj : ∀ k t, Mild (f k t))
    (he : ∀ k t x, |g k t x - f k t x| * ‖S.cool k t‖^2 ≤ C * leak S k t x) :
    |tally (record F g) (tap S h D) u - tally (record F f) (tap S h D) u| ≤
      B^2*C * (n*(F.m.δ^2*(11+32*m))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.tax hm) (by positivity : 0 ≤ B^2*C))
  unfold tally
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  let y := combine u (fun i => tap S h D k i t)
  have hy : y^2 ≤ B^2 * ‖S.cool k t‖^2 := by
    rw [← mul_pow]
    exact sq_le_sq.mpr ((H.reach hb hf hu k t).trans (le_abs_self _))
  have h₁ := weighted F (hi k t).int n le_rfl t
  have h₂ := weighted F (hj k t).int n le_rfl t
  have h₃ := weighted F (leak_mild S k t).int n le_rfl t
  unfold record
  rw [← sub_mul,← integral_sub h₁ h₂,← integral_mul_const,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (h₃.const_mul _) (ae_of_all _ fun x => ?_))
  have hp := (present F n le_rfl t x).le
  change |(F.likelihood n t x * _ - _)*y^2| ≤ _
  rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sq_nonneg y)]
  refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ F.likelihood n t x *
    |g k t x - f k t x|)).trans ?_
  convert mul_le_mul_of_nonneg_left (he k t x)
    (mul_nonneg hp (sq_nonneg B)) using 1 <;> ring

end LongTails.Proofs.PowerMarginBand
