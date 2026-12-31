import LongTails.Proofs.PowerMarginLimits
import LongTails.Proofs.PowerMarginShade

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

noncomputable def sizeBound (m l n : ℕ) (M : Model) (h B : ℝ) :=
  let R := mass M h m n
  √R + (B*√(4*R) + (2*l+2)*((l+1)*(B*√R)))

lemma sq_bound (m l : ℕ) (M : Model) (h : ℝ) (hb : 0 ≤ B) :
    n*(price M h)^2 ≤ (sizeBound m l n M h B)^2 := by
  have hp : 0 ≤ mass M h m n := by unfold mass unitCost; positivity
  have hh : (price M h)^2 ≤ unitCost M h m :=
    le_mul_of_one_le_right (sq_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans ?_
  unfold sizeBound
  dsimp only
  exact (sq_sqrt hp).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _)
    (le_add_of_nonneg_right (by positivity)) 2)

lemma control (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ)
    (hl : n ≤ 2^l) (hb : 0 ≤ B) (hf : ∀ t, Family (fun i => D i t) B)
    (hd : Ready S D) {U : Tape n → Submodule ℝ V} (hu : ∀ i t x, D i t x ∈ U t)
    (hr : ∀ t, (finrank ℝ (U t) : ℝ) ≤ 4*n)
    (ht : ∑ t, weight F n t * finrank ℝ (U t) ≤ 4 * mass F.m h m n) :
    let Q := sizeBound m l n F.m h B
    Control Z D l h (logs F B h) B Q ∧
    Checked (fun i => enlist F (D i)) Q := by
  intro Q
  have hp := weighed F hb hf hu ht
  have hs := martingale F S.cool_known _ (local_size H hm)
  have hx := err_scale hl hd hb hs hf hp
  have hw : Checked (fun i => enlist F (D i)) Q := by
    refine hp.mono ((le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_left (sqrt_nonneg _)))
    positivity
  refine ⟨assemble Z hl hd hb hf hu hr H (sq_bound _ _ _ _ hb) ?_ (random hd Z hl hw),hw⟩
  exact hx.mono (le_add_of_nonneg_left (sqrt_nonneg _))

lemma capped (H : Layer S h) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ)
    (hl : n ≤ 2^l) (hb : 0 ≤ B)
    (hy : ∀ t, (Y t).IsSymmetric) (hp : Frozen S Y) (hf : ∀ t x, ‖Y t x‖ ≤ B*‖x‖) :
    let A := 2*((l:ℝ)+2)*B
    let Q := sizeBound m l n F.m h A
    let D := PowerMarginOverhang.wave S Y
    Control Z D l h (logs F A h) A Q ∧ Checked (fun i => enlist F (D i)) Q := by
  exact control Z H hm hl (by positivity)
    (fun t => PowerMarginDrops.bound (S.nested t) (hy t) (hf t) hb hl)
    (prepared S hy hp) (U:=room S Y)
    (fun i t x => support (S.nested t) i.isLt x) (capacity S Y) (amount H hm Y)

end LongTails.Proofs.PowerMarginLimits
