import LongTails.Proofs.CoarseValueMask
import LongTails.Proofs.StationarityPulseOracle
import LongTails.Setups.HighDimensionalCoarseValueStationarity

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.CoarseValueStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Proofs.CorruptedFirstOrderChain (Method)
open LongTails.Proofs.StationarityPulse LongTails.Proofs.StationarityPulseOracle
open LongTails.Proofs.HighProbabilityTwoPointFailure (unitVector unitVector_norm)

namespace LongTails.Proofs.CoarseValuePulse

open Classical

lemma adversary (p : Params) (hp : Setups.HighDimensionalCoarseValueStationarity.spec.valid p)
    (A : Method p.d) (N : ℕ) (hbig : p.k < N)
    (hn : (N : ℝ) ≤ p.k * Real.sqrt (p.L * min p.η p.Δ) / (128 * p.ε)) :
    ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (ℝ × Space p.d)),
      spec.admissible p f O ∧
      ¬spec.successful p f (fun z : A.Seed × ((j : ℕ) → O.Seed j) =>
        execute O A (fun _ => N) z.1 z.2) ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hη, hL, he, hreg, hd⟩ := hp
  have hd0 : 0 < p.d := by
    apply lt_of_lt_of_le _ hd
    positivity
  let e := unitVector p.d hd0
  have he' : ‖e‖ = 1 := unitVector_norm p.d hd0
  let D := min p.η p.Δ
  have hkN : (p.k : ℝ) < N := by exact_mod_cast hbig
  change (N : ℝ) ≤ p.k * Real.sqrt (p.L * D) / (128 * p.ε) at hn
  rw [le_div_iff₀ (by positivity)] at hn
  have hk : 0 < (p.k : ℝ) := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hn
    nlinarith
  have hs : 128 * p.ε < Real.sqrt (p.L * D) := by
    apply lt_of_mul_lt_mul_left _ hk.le
    nlinarith
  have hD : 0 < D := pos_of_mul_pos_right (Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt (p.L * D))) hL.le
  let M := ⌊Real.sqrt (p.L * D) / (16 * p.ε)⌋₊
  have hfl : Real.sqrt (p.L * D) < (M + 1 : ℝ) * (16 * p.ε) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm : 4 ≤ M := by
    exact_mod_cast (show (4 : ℝ) ≤ M by nlinarith)
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hm0 : 0 < (M : ℝ) := by linarith
  have hN : 4 * N ≤ M * (p.k + 1) := by
    have hs' : Real.sqrt (p.L * D) ≤ 32 * M * p.ε := by nlinarith
    have h1 : 4 * (N : ℝ) ≤ M * (p.k + 1 : ℝ) := by
      apply le_of_mul_le_mul_right _ he
      nlinarith [mul_le_mul_of_nonneg_left hs' hk.le, mul_pos hm0 he]
    exact_mod_cast h1
  let P := D / (16 * p.ε)
  let H := 8 * M * p.ε
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := by unfold H; positivity
  have hsm : 2 * M * H ≤ p.L * P := by
    have hf : (M : ℝ) ≤ Real.sqrt (p.L * D) / (16 * p.ε) := Nat.floor_le (by positivity)
    have hh := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp hf) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    unfold P H
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  have hacc : p.ε < H * (1 / (4 * M)) := by unfold H; field_simp; linarith
  have hval (i : Fin M) (x : Space p.d) : |loss P H e i x| ≤ D / 2 := by
    rw [loss, abs_mul, abs_of_pos (mul_pos hP hH)]
    apply (mul_le_mul_of_nonneg_left (primitive_bound hm' _) (mul_pos hP hH).le).trans
    unfold P H
    exact le_of_eq (by field_simp; ring)
  let hit := fun (i : Fin M) (x : Space p.d) => signal i (⟪e, x⟫ / P) ≠ 0
  let r : ℝ × Space p.d := (0, (H * mass M) • e)
  have heq (i : Fin M) (x : Space p.d) (h : ¬hit i x) : gradient (loss P H e i) x = r.2 := by
    have hz : signal i (⟪e, x⟫ / P) = 0 := not_ne_iff.mp h
    rw [loss_eq hP H e hm', field, hz, sub_zero]
  have hout (i : Fin M) (x : Space p.d) (h : ¬hit i x) : p.ε < ‖gradient (loss P H e i) x‖ := by
    rw [heq i x h]
    simp only [r, norm_smul, he', mul_one, Real.norm_eq_abs]
    exact (hacc.trans_le (mul_le_mul_of_nonneg_left (mass_lower hm') hH.le)).trans_le (le_abs_self _)
  obtain ⟨i, hi⟩ := CoarseValueMask.failure p A r hit (fun i j x => signal_unique i j _)
    (loss P H e) hout N hm hN
  refine ⟨loss P H e i, CoarseValueMask.mask p (loss P H e i) r (hit i), ?_, hi⟩
  refine ⟨fun x => ?_, fun x y => ?_, ⟨-D / 2, fun x => ?_, ?_⟩,
    gradient (loss P H e i), fun x => ?_, CoarseValueMask.safe _ _ _ hη ?_⟩
  · rw [loss_eq hP H e hm']
    exact loss_grad hP H e hm' i x
  · rw [loss_eq hP H e hm', loss_eq hP H e hm']
    exact field_lip hP hH he' hm' hsm i x y
  · linarith [(abs_le.mp (hval i x)).1]
  · have : D ≤ p.Δ := min_le_right _ _
    linarith [(abs_le.mp (hval i p.x0)).2]
  · rw [sub_self, norm_zero]
    positivity
  · intro x hx
    refine ⟨?_, (heq i x hx).symm⟩
    simp only [r, zero_sub, abs_neg]
    have : D ≤ p.η := min_le_left _ _
    linarith [hval i x]

end LongTails.Proofs.CoarseValuePulse
