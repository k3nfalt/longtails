import LongTails.Proofs.PowerMarginLayer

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

noncomputable def power (n : ℕ) (A G : ℝ) :=
  1 + n * (G+2*(1+n)) / A^2

noncomputable def logCost (n : ℕ) (A G : ℝ) :=
  log ((power n A G)^2)

variable {A : ℝ}

lemma cover (ha : 0 < A) (hg : 0 ≤ G) (hq : n*A^2 ≤ Q^2) :
    Cover n Q (logCost n A G) (power n A G) G := by
  let c := power n A G
  have hc : 1 ≤ c := by unfold c power; simp; positivity
  have hp : 0 < c := zero_lt_one.trans_le hc
  have hm : (n:ℝ)^2*(G+2*(1+n)) ≤ Q^2*c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hp.le)
    unfold c power
    rw [mul_add ((n:ℝ)*A^2) 1,mul_one]
    rw [mul_assoc (n:ℝ) (A^2),mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    nlinarith [show 0 ≤ (n:ℝ)*A^2 by positivity]
  refine ⟨log_nonneg (one_le_pow₀ hc),hp,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (sq_nonneg _)).trans hm
  change (n:ℝ)^2*c/exp (log (c^2))*(2*(1+n)) ≤ _
  rw [exp_log (sq_pos_of_pos hp),sq c,div_mul_eq_div_div,mul_div_cancel_right₀ _ hp.ne',
    div_mul_eq_mul_div,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg) (sq_nonneg _)).trans hm

noncomputable def lightCost (F : Forest n E) (B : ℝ) :=
  8*(B^4*(4*n:ℝ)^2*(16*(n+1))^4+(n*(B*steep F))^4)

noncomputable def logs (F : Forest n E) (B h : ℝ) :=
  logCost n (price F.m h) (lightCost F B)

lemma assemble (hl : n ≤ 2^l) (hd : Ready S D) (hb : 0 ≤ B)
    (hf : ∀ t, Family (fun i => D i t) B)
    {U : Tape n → Submodule ℝ V} (hu : ∀ i t x, D i t x ∈ U t)
    (hr : ∀ t, (finrank ℝ (U t) : ℝ) ≤ 4*n)
    (H : Layer S h)
    (hn : n*(price F.m h)^2 ≤ Q^2)
    (hq : Checked (fun i => pack F (err S D i)) Q)
    (hp : Checked (fun i => pack F (out Z (mat D) i)) Q) :
    Control Z D l h (logs F B h) B Q := by
  have ha : 0 < price F.m h := by
    have := H.hh; have := F.m.hδ; unfold price; positivity
  have hc := cover ha (show 0 ≤ lightCost F B by unfold lightCost; positivity) hn
  refine ⟨hl,hd,hb,hf,hn,hq,hp,⟨_,_,hc,fun _ hv => fine hd hb hf hu hr ?_ hv⟩,
    ⟨_,_,hc.smaller ?_,fun _ hv => random_light Z hd hf hu hr hv⟩⟩
  · intro i t
    exact (H.span i t).trans (by nlinarith [H.hh,H.hh'])
  unfold lightCost
  norm_num
  positivity

end LongTails.Proofs.PowerMarginLimits
