import LongTails.Proofs.PowerMarginLayer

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

open PowerMarginKernel

open scoped Classical in
noncomputable def slice (S : Shelf F V) (w r : ℝ) (k : Fin n) (t : Tape n) (x : E) :=
  if active F.m.γ r ‖S.cool k t‖ then
    F.m.δ * capGain F.m w * (polarity (t k)*bend (w⁻¹^2) (F.gap k t x))
  else 0

omit [BorelSpace E] in
lemma slice_mild (S : Shelf F V) (w r : ℝ) (k : Fin n) (t : Tape n) :
    Mild (slice S w r k t) := by
  unfold slice
  split
  · exact (Mild.const _).mul ((Mild.const _).mul ((bend_mild (sq_nonneg _)).comp
      (show Continuous (F.gap k t) by unfold Forest.gap; fun_prop)))
  exact Mild.const _

lemma correction (m : Model) (ha : r < w)
    {b : ℝ} (hs : Shape w b) (y t z : ℝ) :
    |y*bend (w⁻¹^2) t -
      (tint m w r y t*bend (w⁻¹^2) t +
        pale m w r t*PowerMarginMellin.slope (w⁻¹^2/b^2) z / b^3)| ≤ 328*mag m t := by
  rw [tint,pale,ite_eq_right ha.not_ge,ite_eq_right ha.not_ge,sub_mul,neg_mul,neg_div,
    (show ∀ a b c : ℝ, a - (a-b + -c) = b+c by intros; ring)]
  refine (abs_add_le _ _).trans ?_
  have hh := drag_times m (sq_nonneg (w⁻¹)) t
  rw [abs_div,abs_mul (push m _),abs_of_pos (pow_pos hs.hb 3)]
  have hx := mul_le_mul (push_size m t)
    (slope_size (by positivity : 0 ≤ w⁻¹^2/b^2) z) (abs_nonneg _)
    (mul_nonneg (by norm_num) (hp m _).le)
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs.hl 3
  have he : |push m t| * |PowerMarginMellin.slope (w⁻¹^2/b^2) z| / b^3 ≤ 288*mag m t := by
    rw [div_le_iff₀ (pow_pos hs.hb 3)]
    nlinarith [mul_le_mul_of_nonneg_left hb (hp m t).le]
  linarith

noncomputable def leak (S : Shelf F V) (k : Fin n) (t : Tape n) (x : E) :=
  6*F.m.δ^2 + ‖S.cool k t‖ * mag F.m (F.gap k t x)^2

omit [BorelSpace E] in
lemma excess (H : Strip S h r w) (k : Fin n) (t : Tape n) (x : E) :
    |slice S w r k t x - arc Z w r k t x| * ‖S.cool k t‖^2 ≤
      656*h^2 * leak S k t x := by
  have hr := H.hr
  have hw := H.hw
  have hg : 0 ≤ leak S k t x := by unfold leak; positivity
  unfold slice arc
  by_cases ha : active F.m.γ r ‖S.cool k t‖
  · rw [ite_eq_left ha,ite_eq_left ha]
    by_cases hf : w ≤ r
    · simp only [curve,tint,pale,ite_eq_left hf,zero_mul,zero_div,add_zero,sub_self,abs_zero]
      positivity
    have hw' := lt_of_not_ge hf
    have hm := F.m.hδ
    have hc : 0 < capGain F.m w := by unfold capGain gain; positivity
    rw [← mul_sub,abs_mul,abs_of_pos (mul_pos hm hc)]
    have hh := correction F.m hw' (shape hw hr (norm_nonneg _) ha.1)
      (polarity (t k)) (F.gap k t x) (value Z w r k t x)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (mul_pos hm hc).le) (sq_nonneg _)).trans ?_
    have hb : capGain F.m w ^ 2 * ‖S.cool k t‖ ≤ 6 :=
      (mul_le_mul_of_nonneg_left ha.1 (sq_nonneg _)).trans
        (wide (hw.trans_le (le_max_left _ _)) hr H.range (hw'.le.trans (le_max_left _ _)))
    have hl : F.m.δ*capGain F.m w*mag F.m (F.gap k t x)*‖S.cool k t‖ ≤ leak S k t x := by
      have ht := mul_le_mul_of_nonneg_left hb (sq_nonneg F.m.δ)
      have hu := mul_nonneg (sq_nonneg (F.m.δ*capGain F.m w-mag F.m (F.gap k t x)))
        (norm_nonneg (S.cool k t))
      unfold leak at *
      linarith
    have he := mul_le_mul hl (ha.1.trans H.hr') (norm_nonneg _) hg
    convert mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 328) using 1 <;> ring
  rw [ite_eq_right ha,ite_eq_right ha,sub_self,abs_zero,zero_mul]
  positivity

end LongTails.Proofs.PowerMarginBand
