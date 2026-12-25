import LongTails.Setups.HighDimensionalCorruptedValuePrecision
import LongTails.Proofs.PrecisionMask

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision
open LongTails.Proofs.StationarityPulse LongTails.Proofs.StationarityPulseOracle
open LongTails.Proofs.PrecisionMask LongTails.Proofs.HighProbabilityTwoPointFailure

namespace LongTails.Proofs.PrecisionPulse

lemma adversary (p : Params) (hp : Setups.HighDimensionalCorruptedValuePrecision.spec.valid p)
    (A : Solver p.d) (N : ℕ)
    (hk : p.k < N)
    (hn : N ≤ ⌊p.k * Real.sqrt (p.L * min p.η p.Δ) / (128 * p.ε)⌋₊) :
    ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (ℝ × Space p.d)),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun z : A.Seed × ((j : ℕ) → O.Seed j) => execute O A (fun _ => N) z.1 z.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨⟨hL, he, hreg, hd⟩, hη⟩ := hp
  let D := min p.η p.Δ
  let V := p.L * D
  have hN : (N : ℝ) * (128 * p.ε) ≤ p.k * Real.sqrt V :=
    (le_div_iff₀ (by positivity)).mp ((Nat.le_floor_iff' (by omega : N ≠ 0)).mp hn)
  have hk' : (p.k : ℝ) < N := by exact_mod_cast hk
  have hbig : 128 * p.ε < Real.sqrt V := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p.k)]
  have hV : 0 < V := Real.sqrt_pos.mp (by linarith)
  have hD : 0 < D := pos_of_mul_pos_right hV hL.le
  let M := ⌊Real.sqrt V / (16 * p.ε)⌋₊
  have hfl : Real.sqrt V < ((M : ℝ) + 1) * (16 * p.ε) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm : 4 ≤ (M : ℝ) := by nlinarith
  have hm' : 1 ≤ (M : ℝ) := by linarith
  have hmax : (M : ℝ) * (16 * p.ε) ≤ Real.sqrt V :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hsize : (16 * M * p.ε) ^ 2 ≤ V := by
    rw [← Real.sq_sqrt hV.le]
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  let P := D / (16 * p.ε)
  let H := 8 * M * p.ε
  have hP : 0 < P := by unfold P; positivity
  have hm0 : 0 < (M : ℝ) := by linarith
  have hH : 0 < H := by unfold H; positivity
  have hsm : 2 * M * H ≤ p.L * P := by
    unfold P H
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    unfold V at hsize
    nlinarith
  have hgap : 2 * (P * H * (1 / M)) = D := by unfold P H; field_simp; ring
  have hd0 : 0 < p.d := lt_of_lt_of_le (by positivity) hd
  let e := unitVector p.d hd0
  have hu : ‖e‖ = 1 := unitVector_norm _ _
  let v : ℝ × Space p.d := (0, (H * mass M) • e)
  have hv : p.ε < ‖v.2‖ := by
    have hacc : p.ε < H * (1 / (4 * M)) := by unfold H; field_simp; linarith
    simp only [v, norm_smul, Real.norm_eq_abs, hu, mul_one]
    exact (hacc.trans_le (mul_le_mul_of_nonneg_left (mass_lower hm') hH.le)).trans_le
      (le_abs_self _)
  have huniq (i : Fin M) (x : Space p.d)
      (hi : ¬ accurate p (loss P H e i) (gradient (loss P H e i)) x v) :
      signal i (⟪e, x⟫ / P) ≠ 0 := by
    intro hz
    apply hi
    constructor
    · simp only [v, zero_sub, abs_neg]
      exact (loss_bound hP hH e hm' i x).trans (by linarith [show D ≤ p.η from min_le_left _ _])
    · simp [loss_eq hP H e hm', field, hz, v]
  have hcount : 4 * (N : ℝ) ≤ M * (p.k : ℝ) := by
    have hmin : Real.sqrt V ≤ 32 * M * p.ε := by nlinarith
    apply le_of_mul_le_mul_right _ he
    nlinarith [mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℝ) p.k)]
  obtain ⟨i, hi⟩ := hidden p (loss P H e) v
    (fun i j x a b => signal_unique i j _ (huniq i x a) (huniq j x b))
    hv A N (by exact_mod_cast hm) hcount
  refine ⟨loss P H e i, mask p (loss P H e i) v, ?_, hi⟩
  refine ⟨fun x => ?_, fun x y => ?_, ⟨-(P * H * (1 / M)), fun x => ?_, ?_⟩,
    gradient (loss P H e i), fun x => ?_, limited p hη _ _⟩
  · rw [loss_eq hP H e hm']
    exact loss_grad hP H e hm' i x
  · rw [loss_eq hP H e hm', loss_eq hP H e hm']
    exact field_lip hP hH hu hm' hsm i x y
  · exact (abs_le.mp (loss_bound hP hH e hm' i x)).1
  · linarith [(abs_le.mp (loss_bound hP hH e hm' i p.x0)).2, show D ≤ p.Δ from min_le_right _ _]
  · rw [sub_self, norm_zero]
    positivity

end LongTails.Proofs.PrecisionPulse
