import LongTails.Proofs.PowerMarginTap
import LongTails.Proofs.PowerMarginScale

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

noncomputable def factor (l : ℕ) (K B : ℝ) :=
  ((l:ℝ)+1)*(B*(8+2*(l+1))) + (2*l+1)*((l+1)*(K+66*(l+1)^2+2)) +
    2*((l+1)*(K+64*(l+1)^2+2))

namespace Strip

variable (H : Strip S h r w)

lemma pool (hl : n ≤ 2^l) (hw : w ≤ r) (hq : 0 ≤ Q)
    (hn : n*(price F.m h)^2 ≤ Q^2) :
    Checked (fun i => pack F (gauge (H.lamp Z).wave i))
      ((8+2*(l+1))*(zoom w r*Q)) := by
  have hz : 0 < zoom w r := by have := H.hr; have := H.hw; unfold zoom; positivity
  exact (Lamp.energy (H.tight Z hl) H.pos (sq_nonneg _) (H.gentle_bound Z hw)
    (focused Z H.hw H.hr H.range hw H.hγ)).mono
      (energy_bound H.pos hz.le hq H.local_charge H.local_drift hn)

lemma output_fine (hl : n ≤ 2^l) (hw : w ≤ r) (hd : Ready S D) (hb : 0 ≤ B)
    (hf : ∀ t, Family (fun i => D i t) B) (hn : n*(price F.m h)^2 ≤ Q^2)
    (hc : Cover n Q K W G)
    (hi : ∀ u, Test u → Light F (mix u (err S D)) G)
    (hq : Checked (fun i => pack F (err S D i)) Q) :
    Checked (fun i => pack F (out Z (stack (H.dialer Z) D) i))
      (lever w r * (factor l K B * Q)) := by
  have hz : 0 < zoom w r := by have := H.hr; have := H.hw; unfold zoom; positivity
  have hz' : zoom w r ≤ 1 := (div_le_one (by have := H.hr; positivity : 0 < 2*r)).mpr
    (by linarith [H.hr])
  have hc' := multiply _ _ (H.lamp Z).wave_stable hd hl hb hf (H.pool Z hl hw hq.nonneg hn)
  have hh := Lamp.sum_back hl (H.tight Z hl) H.pos (sq_nonneg _)
    (H.gentle_bound Z hw) (H.frame Z hl) hc.hk hc.hw hi hq
  have he := bias_bound H.pos (sq_nonneg ((l:ℝ)+1)) H.local_drift (pow_le_one₀ hz.le hz')
  have hq' := hq.nonneg
  have hk := hc.hk
  have hn' : Lamp.margin n Q ((l+1:ℝ)^2) W G K +
      √(2*(3072*F.m.δ^4*w^2)*((l+1:ℝ)^2)^2/(price F.m h)^4)*Q ≤
      (K+66*(l+1:ℝ)^2+2)*Q := by
    exact (add_le_add (hc.upper hq' (sq_nonneg _)) (mul_le_mul_of_nonneg_right he hq')).trans_eq
      (by ring)
  rw [dialer,ite_eq_left hw,lever,min_eq_left ((one_le_div H.hw).mpr hw),mul_one]
  refine (handle hl ((H.current Z).trace hd) hz.le hc' hh).mono ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ (l:ℝ)+1)) hz.le)
      (by positivity : 0 ≤ 2*(l:ℝ)+1))).trans ?_
  unfold factor
  rw [add_mul (_+_) (2*((l+1:ℝ)*(K+64*(l+1)^2+2))) Q,mul_add (zoom w r)]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

lemma output_coarse (hl : n ≤ 2^l) (hw : r < w) (hd : Ready S D) (hb : 0 ≤ B)
    (hc : Cover n Q K W G)
    (hi : ∀ u, Test u → Light F (mix u (out Z (mat D))) G)
    (hq : Checked (fun i => pack F (out Z (mat D) i)) Q) :
    Checked (fun i => pack F (out Z (stack (H.dialer Z) D) i))
      (lever w r * (factor l K B * Q)) := by
  have hz : lever w r = 1/2 := by
    rw [lever,min_eq_right ((div_le_one H.hw).mpr hw.le),zoom]
    have := H.hr
    have := H.hw
    field_simp
  have hh := Lamp.sum_out hl hd (sq_nonneg _) (H.frame Z hl) hc.hk hc.hw hi hq
  rw [dialer,ite_eq_right hw.not_ge,hz]
  have hk := hc.hk
  have hq' := hq.nonneg
  refine hh.mono ((mul_le_mul_of_nonneg_left (hc.upper hq' (sq_nonneg _))
    (by positivity : 0 ≤ (l:ℝ)+1)).trans ?_)
  unfold factor
  rw [add_mul (_+_) (2*((l+1:ℝ)*(K+64*(l+1)^2+2))) Q,mul_add (1/2:ℝ)]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end Strip

end LongTails.Proofs.PowerMarginBand
