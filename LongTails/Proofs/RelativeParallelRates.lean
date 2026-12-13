module

public import LongTails.Proofs.RelativeSpectralModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section

open scoped Real

namespace LongTails.Proofs.RelativeParallelRates

open RelativeSpectralModel

variable {d m P T : ℕ} {L R ε α p K : ℝ}

lemma spectrum (hL : 0 < L) (hR : 0 < R) (he : 0 < ε) (hp : 0 < p) (hp1 : p ≤ 1)
    (hreg : 80 * ε ≤ L * R * p)
    (hK : K = (L * R * p / (40 * ε)) ^ (1 / p))
    (hd : ⌈K⌉₊ + 4 ≤ 2 * d) (hT : T ≤ ⌊K / 2⌋₊) :
    T + 2 ≤ d ∧ 8 * ε / R ≤ L ∧
    Nonempty (Model d T (8 * ε / R) L (Real.cos (p * π / 2)) R) := by
  let s := Real.sin (p * π / 2)
  have hps : p ≤ s := by
    have hh := Real.mul_le_sin (x := p * π / 2) (by positivity) (by nlinarith [Real.pi_pos])
    have heq : 2 / π * (p * π / 2) = p := by
      have := Real.pi_pos
      field_simp
    rw [heq] at hh
    exact hh
  have hs : 0 < s := hp.trans_le hps
  let a := L * R * p / (40 * ε)
  have ha : 2 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hk : 2 ≤ K := by
    rw [hK]
    have h1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
    have h2 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ a by linarith) h1
    rw [Real.rpow_one] at h2
    exact ha.trans h2
  have hk0 : 0 < K := by linarith
  have ht : (T : ℝ) ≤ K / 2 := le_trans (Nat.cast_le.mpr hT) (Nat.floor_le (by positivity))
  have htd : T + 2 ≤ d := by
    have hh : 2 * T ≤ ⌈K⌉₊ := by
      exact_mod_cast (show 2 * (T : ℝ) ≤ (⌈K⌉₊ : ℝ) by linarith [Nat.le_ceil K])
    omega
  have hμ : 8 * ε / R ≤ L * p / 10 := by
    rw [div_le_iff₀ hR]
    linarith
  refine ⟨htd, by nlinarith, ?_⟩
  let r := 1 - 1 / K
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ hk0).mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (by positivity)
  let c := r * L * p / 5
  have hz : 8 * ε / R * r = c * (1 - r) ^ p := by
    have hkp : K ^ p = a := by
      rw [hK, one_div, Real.rpow_inv_rpow (by positivity) hp.ne']
    rw [show 1 - r = K⁻¹ by unfold r; rw [one_div]; ring, Real.inv_rpow hk0.le, hkp]
    unfold c a
    field_simp
    ring
  have hg : 1 / 2 ≤ r ^ T := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) T
    rw [show 1 + (r - 1) = r by ring] at h
    refine le_trans ?_ h
    have htt : (T : ℝ) / K ≤ 1 / 2 := (div_le_iff₀ hk0).mpr (by linarith)
    unfold r
    rw [one_div K]
    rw [div_eq_mul_inv] at htt
    linarith
  have hc : 8 * ε / R + 2 * c / s ≤ L / 2 := by
    have hh : 2 * c / s ≤ 2 * L / 5 := by
      rw [div_le_iff₀ hs]
      unfold c
      nlinarith only [mul_le_mul_of_nonneg_right hr1.le (mul_nonneg hL.le hp.le),
        mul_le_mul_of_nonneg_left hps hL.le]
    nlinarith
  exact construct htd hp hp1 hr hr1 hz hg (by positivity) (by unfold c; positivity) hc hR.le

lemma threshold (hp : 0 < p) (hp1 : p ≤ 1) (hα : Real.cos (p * π / 2) < α)
    (hα1 : α < 1) (hP : 0 < P) (hd : T + 2 ≤ d)
    (hm : 1024 * Real.log (32 * (d : ℝ) ^ 2 * P) ≤ m * (α ^ 2 - Real.cos (p * π / 2) ^ 2)) :
    let β := Real.cos (p * π / 2)
    ∃ δ : ℝ, 0 < m ∧ 0 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ β ^ 2 + (2 * δ) ^ 2 ≤ α ^ 2 ∧
      (T + 1 : ℝ) * P * (2 * d) * (2 * Real.exp (-(δ ^ 2 * m / 8))) ≤ 1 / 4 := by
  intro β
  have ht : 0 < p * π / 2 := by positivity
  have ht' : p * π / 2 ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hb : 0 ≤ β := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht'⟩
  change β < α at hα
  let D := α ^ 2 - β ^ 2
  have hD : 0 < D := by unfold D; nlinarith
  let δ := Real.sqrt D / 4
  let N := 32 * (d : ℝ) ^ 2 * P
  change 1024 * Real.log N ≤ m * D at hm
  have hd' : (T : ℝ) + 2 ≤ d := by exact_mod_cast hd
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hN : 1 < N := by
    unfold N
    nlinarith [mul_le_mul_of_nonneg_left hP' (sq_nonneg (d : ℝ)), Nat.cast_nonneg (α := ℝ) T]
  have hl := Real.log_pos hN
  have hm' : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, Nat.cast_zero, zero_mul] at hm
    linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : δ ^ 2 = D / 16 := by unfold δ; rw [div_pow, Real.sq_sqrt hD.le]; ring
  refine ⟨δ, hm', hb, hδ, ?_, ?_, ?_⟩
  · unfold D at heq
    nlinarith [sq_nonneg β]
  · unfold D at heq
    nlinarith
  · have hh : Real.exp (-(δ ^ 2 * m / 8)) ≤ N⁻¹ := by
      rw [← Real.exp_log (by linarith : 0 < N), ← Real.exp_neg, Real.exp_le_exp, heq]
      linarith
    have hd0 : 0 < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) T]
    calc
      _ ≤ (2 * (d : ℝ)) * P * (2 * d) * (2 * N⁻¹) := by
        gcongr
        linarith
      _ = 1 / 4 := by unfold N; field_simp; ring

end LongTails.Proofs.RelativeParallelRates
