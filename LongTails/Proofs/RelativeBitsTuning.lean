import LongTails.Setups.HighDimensionalRelativeGradientBits
import LongTails.Proofs.RelativeBitsChannels

namespace LongTails.Proofs.RelativeBitsTuning

open LongTails.Setups.RelativeGradientBits
open RelativeBitsChannels RelativeBitsGeometry

variable {d : ℕ} (p : Params)

structure Sized (X : Block d) (n N : ℕ) : Prop where
  ht : 0 < X.T
  ha : 0 < X.a
  hs : 0 < X.s
  hd : 2048 * X.T * (Nat.log 2 d + 2) ≤ d
  hN : N < X.T * (n + 2)
  hn : 32 * p.B * n ≤ d
  smooth : 3 * (X.a * 2 ^ 39 * (X.s⁻¹) ^ 2) ≤ p.L / 8
  gap : X.a * (134 + X.T * 2 ^ 16) ≤ p.Δ / 2

structure Fit {m : ℕ} (X : Block d) (Y : Block m) (U : Split p.d d m) (n N : ℕ) : Prop where
  hx : Sized p X 0 N
  hy : Sized p Y n N
  lx : X.start = left U p.x0
  ly : Y.start = right U p.x0
  small : 0 < n → p.ρ ≤ 1 / 2
  scale : p.ρ * Y.s ^ 2 ≤ X.s ^ 2
  hidden : 4 * p.ρ * (10000 * (Y.a / Y.s)) ^ 2 ≤ (X.a / (3 * X.s)) ^ 2
  large : 4 * p.ε ≤ Y.a / (3 * Y.s)

noncomputable def build (x : Space d) (T : ℕ) (e : ℝ) : Block d :=
  let s := 2 ^ 52 * e / p.L
  ⟨T, 24 * e * s, s, x⟩

lemma size (hL : 0 < p.L) (x : Space d) {T n N : ℕ} {e : ℝ} (he : 0 < e)
    (ht : 0 < T) (hd : 2048 * T * (Nat.log 2 d + 2) ≤ d)
    (hN : N < T * (n + 2)) (hn : 32 * p.B * n ≤ d)
    (h : T * (2 ^ 78 * e ^ 2) ≤ p.L * p.Δ) : Sized p (build p x T e) n N := by
  have hs : 0 < 2 ^ 52 * e / p.L := by positivity
  refine ⟨ht, mul_pos (by positivity) hs, hs, hd, hN, hn, ?_, ?_⟩
  · simp only [build]
    field_simp
    norm_num
  · have ht' : (1 : ℝ) ≤ T := by exact_mod_cast ht
    simp only [build]
    field_simp
    nlinarith only [h, mul_le_mul_of_nonneg_right ht' (sq_nonneg e), sq_nonneg e]

lemma tune (hp : LongTails.Setups.HighDimensionalRelativeGradientBits.spec.valid p) {N : ℕ}
    (hb : N ≤ ⌊min (1 / p.ρ) (1 + (p.d : ℝ) / p.B) * p.L * p.Δ /
      (2 ^ 128 * p.ε ^ 2)⌋₊) :
    ∃ (X : Block (p.d / 2)) (Y : Block (p.d - p.d / 2))
      (U : Split p.d (p.d / 2) (p.d - p.d / 2)) (n : ℕ), Fit p X Y U n N := by
  obtain ⟨⟨⟨hd, hB, hL, hΔ, he⟩, hρ, hu⟩, ht, hdim⟩ := hp
  let k := p.d / 2
  let d := p.d - k
  have ed : p.d = k + d := by unfold d k; omega
  let U := partition ed
  let r := min (1 / p.ρ) (1 + (p.d : ℝ) / p.B)
  have hr : 1 ≤ r := le_min ((one_le_div hρ).mpr hu) (by simp; positivity)
  have hr0 : 0 < r := by linarith
  have hρr : p.ρ * r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hρ).mp (min_le_left _ _)
  let K := 2 ^ 120 * p.ε ^ 2
  have hk : 0 < K := by unfold K; positivity
  let S := ⌊r * p.L * p.Δ / K⌋₊
  let T := ⌊p.L * p.Δ / K⌋₊
  have ht' : 0 < T := Nat.floor_pos.mpr ((one_le_div hk).mpr ht)
  have hm : T ≤ S := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hr (mul_pos hL hΔ).le]) hk.le
  have hS : 0 < S := ht'.trans_le hm
  have hK : (N : ℝ) * 256 * K ≤ r * p.L * p.Δ := by
    have h := (Nat.cast_le (α := ℝ)).mpr hb
    have h' : (N : ℝ) ≤ r * p.L * p.Δ / (2 ^ 128 * p.ε ^ 2) :=
      h.trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h'
    unfold K
    convert h' using 1
    ring
  have hN : N ≤ S := Nat.le_floor ((le_div_iff₀ hk).mpr
    (by nlinarith only [hK, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hk.le]))
  let n := if p.ρ ≤ 1 / 2 then d / (32 * p.B) else 0
  have hn : 32 * p.B * n ≤ d := by
    unfold n
    split
    · exact Nat.mul_div_le _ _
    · simp
  have hl : 0 < n → p.ρ ≤ 1 / 2 := by unfold n; split <;> simp_all only [lt_self_iff_false,
    implies_true]
  have hrn : r ≤ 64 * ((n : ℝ) + 2) := by
    unfold n
    split
    · have h := Nat.lt_mul_div_succ d (show 0 < 32 * p.B by omega)
      have h' : (d : ℝ) < 32 * p.B * (((d / (32 * p.B) : ℕ) : ℝ) + 1) := by exact_mod_cast h
      refine (min_le_right _ _).trans ?_
      have hBr : (0 : ℝ) < p.B := by exact_mod_cast hB
      rw [← le_sub_iff_add_le', div_le_iff₀ hBr, ed, Nat.cast_add]
      have hkd : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by unfold d k; omega)
      linarith
    · rename_i h
      refine (min_le_left _ _).trans ?_
      rw [div_le_iff₀ hρ]
      norm_num
      linarith
  have hNt : N < T * (n + 2) := by
    have hT : (1 : ℝ) ≤ T := by exact_mod_cast ht'
    have hm' : p.L * p.Δ ≤ 2 * T * K := by
      have h : p.L * p.Δ < ((T : ℝ) + 1) * K :=
        (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
      nlinarith
    have h1 := mul_le_mul hrn hm' (mul_pos hL hΔ).le (by positivity)
    have h2 : (N : ℝ) < T * ((n : ℝ) + 2) := by
      apply lt_of_mul_lt_mul_right _ hk.le
      nlinarith only [hK, h1, show 0 < (T : ℝ) * (n + 2 : ℝ) * K by positivity]
    exact_mod_cast h2
  let e := 2 ^ 18 * p.ε / Real.sqrt r
  have he' : 0 < e := by unfold e; positivity
  have hsq : e ^ 2 = 2 ^ 36 * p.ε ^ 2 / r := by
    unfold e
    rw [div_pow, Real.sq_sqrt hr0.le]
    ring
  change 2048 * S * (Nat.log 2 p.d + 2) ≤ k at hdim
  have hdk : 2048 * S * (Nat.log 2 k + 2) ≤ k := by
    refine le_trans ?_ hdim
    gcongr
    omega
  have hdd : 2048 * T * (Nat.log 2 d + 2) ≤ d := by
    have hkd : k ≤ d := by unfold d k; omega
    refine le_trans ?_ (hdim.trans hkd)
    gcongr
    omega
  have hx : (S : ℝ) * (2 ^ 78 * e ^ 2) ≤ p.L * p.Δ := by
    have h : (S : ℝ) * K ≤ r * p.L * p.Δ :=
      (le_div_iff₀ hk).mp (Nat.floor_le (by positivity))
    rw [hsq]
    field_simp
    unfold K at h
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) S) (sq_nonneg p.ε)]
  have hy : (T : ℝ) * (2 ^ 78 * p.ε ^ 2) ≤ p.L * p.Δ := by
    have h : (T : ℝ) * K ≤ p.L * p.Δ := (le_div_iff₀ hk).mp (Nat.floor_le (by positivity))
    unfold K at h
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sq_nonneg p.ε)]
  refine ⟨build p (left U p.x0) S e, build p (right U p.x0) T p.ε, U, n,
    size p hL _ he' hS hdk (by omega) (by simp) hx,
    size p hL _ he ht' hdd hNt hn hy, rfl, rfl, hl, ?_, ?_, ?_⟩
  · simp only [build]
    field_simp
    rw [hsq]
    field_simp
    nlinarith only [hρr, mul_le_mul_of_nonneg_right hρr (sq_nonneg p.ε), sq_nonneg p.ε]
  · simp only [build]
    field_simp
    rw [hsq]
    field_simp
    nlinarith only [hρr, mul_le_mul_of_nonneg_right hρr (sq_nonneg p.ε), sq_nonneg p.ε]
  · simp only [build]
    field_simp
    norm_num

end LongTails.Proofs.RelativeBitsTuning
