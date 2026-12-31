import LongTails.Proofs.PowerMarginRuler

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

open PowerMarginSignal

structure Twins (T : Shelf F U) (S : Shelf F V) (h : ℝ)
    (d : Fin n → Tape n → U) (D : Fin n → Tape n → V →ₗ[ℝ] V) : Prop where
  visible : Visible d
  same : ∀ i j t, ⟪d i t,d j t⟫ =
      ∑ k, ⟪LinearMap.adjoint (D i t) (basis V k),LinearMap.adjoint (D j t) (basis V k)⟫
  link : ∀ k i t, reach T d k i t = 2*tap S h D k i t

variable {T Z}

omit [FiniteDimensional ℝ U] in
lemma Twins.mass_eq (ht : Twins T S h d D) (u : ℕ → ℝ) :
    (∑ t, weight F n t * ‖combine u (fun i => d i t)‖^2) =
      ‖combine u (fun i => enlist F (D i))‖^2 := by
  simp_rw [PowerMarginImpulse.gram,entries,ht.same,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [BorelSpace E] [FiniteDimensional ℝ U] in
lemma Twins.charge_eq (ht : Twins T S h d D) (u : ℕ → ℝ) (c : Fin n → Tape n → ℝ) :
    tally c (reach T d) u = 4*tally c (tap S h D) u := by
  simp only [tally,combine,ht.link,smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have he (i : Fin n) : u i * (2 * tap S h D k i t) = 2*(u i*tap S h D k i t) :=
    mul_left_comm _ _ _
  simp_rw [he,← mul_sum]
  ring

lemma Twins.limit (ht : Twins T S h d D) (H : Layer S h) (ha : 0 < F.m.a)
    (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hc : Control Z D l h K B Q)
    (hp : Checked (fun i => enlist F (D i)) Q) :
    Checked (fun i => pack F (testVal T d i))
      (√((1+4*overhead l m K B)*Q^2)) := by
  intro u hu
  apply le_sqrt_of_sq_le
  rw [PowerMarginSignal.total T ha ht.visible u,ht.mass_eq,ht.charge_eq]
  have hh := hc.curvature_bound H ha hm hu
  linarith only [(abs_le.mp hh).1,pow_le_pow_left₀ (norm_nonneg _) (hp u hu) 2]

noncomputable def expense (F : Forest n E) (h B : ℝ) (l m : ℕ) :=
  let A := 2*((l:ℝ)+2)*B
  let Q := sizeBound m l n F.m h A
  √((1+4*overhead l m (logs F A h) A)*Q^2)

lemma Twins.output (Z : Auxiliary S)
    (ht : Twins T S h d (PowerMarginOverhang.wave S Y)) (H : Layer S h)
    (ha : 0 < F.m.a) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hl : n ≤ 2^l) (hb : 0 ≤ B)
    (hy : ∀ t, (Y t).IsSymmetric) (hp : Frozen S Y) (hf : ∀ t x, ‖Y t x‖ ≤ B*‖x‖) :
    Checked (fun i => pack F (testVal T d i)) (expense F h B l m) := by
  have hh := capped Z H hm hl hb hy hp hf
  exact ht.limit H ha hm hh.1 hh.2

end LongTails.Proofs.PowerMarginLimits
