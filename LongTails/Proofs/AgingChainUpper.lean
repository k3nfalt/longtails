import LongTails.Proofs.AgingChainLine

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainUpper

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine

open Classical

noncomputable def SS (N : ℕ) : ℝ := ∑ j ∈ Finset.range N, 1 / sc (j + 1) ^ 2

lemma inv_sq_reflect (k : ℕ) : ∑ i ∈ Finset.range k, 1 / sc (k - i) ^ 2 = SS k := by
  unfold SS
  rw [← Finset.sum_range_reflect (fun j => 1 / sc (j + 1) ^ 2) k]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  have e : k - 1 - i + 1 = k - i := by omega
  rw [e]

lemma SS_mono {k N : ℕ} (h : k ≤ N) : SS k ≤ SS N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)

lemma SS_nonneg (N : ℕ) : 0 ≤ SS N := Finset.sum_nonneg (fun _ _ => by positivity)

lemma shift_sum (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), (if k < 2 then 0 else g (k - 2)) = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp

noncomputable def vs (v : ℕ → ℝ) (k : ℕ) : ℝ := if k < 2 then 0 else v (k - 2)

lemma vs_sq_sum (v : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), vs v k ^ 2 ≤ ∑ i ∈ Finset.range N, v i ^ 2 := by
  have e : ∀ k, vs v k ^ 2 = if k < 2 then 0 else v (k - 2) ^ 2 := by
    intro k; unfold vs; split_ifs <;> simp
  simp only [e]
  cases N with
  | zero => simp
  | succ n =>
    rw [shift_sum (fun i => v i ^ 2) n]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun _ _ _ => sq_nonneg _)

section bounds

variable (N : ℕ) (y v : ℕ → ℝ) (ν Γ : ℝ)

noncomputable def LE (y : ℕ → ℝ) (k : ℕ) : ℝ := if Low y k then Em y k else 0

lemma LE_nonneg (k : ℕ) : 0 ≤ LE y k := by
  unfold LE; split_ifs
  · exact (Em_pos y k).le
  · exact le_rfl

lemma LE_le {k : ℕ} (hk : k ≤ N) : LE y k ≤ 7 * Zs N y := by
  unfold LE; split_ifs with h
  · exact Em_low_le N y hk h
  · have := Zs_pos N y; linarith

lemma LE_sum : ∑ k ∈ Finset.range (N + 1), LE y k ≤ 7 * Zs N y := by
  have h := lowSum_le_Zs N y
  unfold lowSum at h
  unfold LE
  exact h

lemma dgq_Em_le (k : ℕ) : |dgq y v k| * Em y k ≤ 20 * (|vs v k| * LE y k) := by
  unfold dgq vs LE
  by_cases hk : k < 2
  · simp [hk]
  · simp only [ifNeg hk]
    by_cases hl : Low y k
    · rw [ifPos hl, abs_mul, abs_of_nonneg (dgate_nonneg _)]
      have := dgate_le (y (k - 2))
      have h1 := abs_nonneg (v (k - 2))
      have h2 := (Em_pos y k).le
      nlinarith [mul_nonneg h1 h2, mul_le_mul_of_nonneg_right this (mul_nonneg h1 h2)]
    · have hy : 1 / 4 ≤ y (k - 2) := by
        by_contra hc
        exact hl ⟨by omega, lt_of_not_ge hc⟩
      rw [ifNeg hl, dgate_of_ge hy]
      simp

lemma ddgq_Em_le {k : ℕ} (hk' : k ≤ N) :
    |ddgq y v k| * Em y k ≤ 4032 * Zs N y * vs v k ^ 2 := by
  have hZ := Zs_pos N y
  unfold ddgq vs
  by_cases hk : k < 2
  · simp [hk]
  · simp only [ifNeg hk]
    by_cases hl : Low y k
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (v (k - 2)))]
      have h1 := ddgate_abs (y (k - 2))
      have h2 := Em_low_le N y hk' hl
      have h3 := (Em_pos y k).le
      have h4 := sq_nonneg (v (k - 2))
      have h5 := abs_nonneg (ddgate (y (k - 2)))
      calc |ddgate (y (k - 2))| * v (k - 2) ^ 2 * Em y k
          = (|ddgate (y (k - 2))| * Em y k) * v (k - 2) ^ 2 := by ring
        _ ≤ (576 * (7 * Zs N y)) * v (k - 2) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (by norm_num)) h4
        _ = 4032 * Zs N y * v (k - 2) ^ 2 := by ring
    · have hy : 1 / 4 ≤ y (k - 2) := by
        by_contra hc
        exact hl ⟨by omega, lt_of_not_ge hc⟩
      rw [ddgate_of_ge hy]
      simp
      positivity

variable (hν : 0 ≤ ν) (hv : ∑ i ∈ Finset.range N, v i ^ 2 ≤ ν ^ 2)
  (hΓ0 : 0 ≤ Γ) (hΓ : (16 / 5) ^ 2 * SS N ≤ Γ ^ 2)

include hν hv hΓ0 hΓ in
lemma dcost_abs {k : ℕ} (hk : k ≤ N) : |dcost y v k| ≤ Γ * ν := by
  have h1 : (∑ i ∈ Finset.range k, dtau (y i) (k - i) * v i) ^ 2 ≤
      (∑ i ∈ Finset.range k, dtau (y i) (k - i) ^ 2) * ∑ i ∈ Finset.range k, v i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ i ∈ Finset.range k, dtau (y i) (k - i) ^ 2 ≤ (16 / 5) ^ 2 * SS k := by
    rw [← inv_sq_reflect, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ha := dtau_abs_le (y i) (m := k - i) (by omega)
    have hn := dtau_nonpos (y i) (k - i)
    have hs := sc_pos (k - i)
    have hq : 0 ≤ 16 / 5 / sc (k - i) := by positivity
    have : dtau (y i) (k - i) ^ 2 ≤ (16 / 5 / sc (k - i)) ^ 2 := by nlinarith
    calc dtau (y i) (k - i) ^ 2 ≤ (16 / 5 / sc (k - i)) ^ 2 := this
      _ = (16 / 5) ^ 2 * (1 / sc (k - i) ^ 2) := by field_simp
  have h3 : ∑ i ∈ Finset.range k, v i ^ 2 ≤ ν ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun _ _ _ => sq_nonneg _)).trans hv
  have h4 : dcost y v k ^ 2 ≤ (Γ * ν) ^ 2 := by
    unfold dcost
    calc (∑ i ∈ Finset.range k, dtau (y i) (k - i) * v i) ^ 2
        ≤ (∑ i ∈ Finset.range k, dtau (y i) (k - i) ^ 2) * ∑ i ∈ Finset.range k, v i ^ 2 := h1
      _ ≤ ((16 / 5) ^ 2 * SS k) * ν ^ 2 :=
          mul_le_mul h2 h3 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            (mul_nonneg (by norm_num) (SS_nonneg k))
      _ ≤ Γ ^ 2 * ν ^ 2 :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (SS_mono hk) (by norm_num)).trans hΓ) (sq_nonneg _)
      _ = (Γ * ν) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h4 (mul_nonneg hΓ0 hν)

include hv in
lemma ddcost_abs {k : ℕ} (hk : k ≤ N) : |ddcost y v k| ≤ 417 * ν ^ 2 := by
  have h3 : ∑ i ∈ Finset.range k, v i ^ 2 ≤ ν ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun _ _ _ => sq_nonneg _)).trans hv
  unfold ddcost
  calc |∑ i ∈ Finset.range k, ddtau (y i) (k - i) * v i ^ 2|
      ≤ ∑ i ∈ Finset.range k, |ddtau (y i) (k - i) * v i ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range k, 417 * v i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [abs_mul, abs_of_nonneg (sq_nonneg (v i))]
        exact mul_le_mul_of_nonneg_right (ddtau_abs_le (y i) (by omega)) (sq_nonneg _)
    _ = 417 * ∑ i ∈ Finset.range k, v i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 417 * ν ^ 2 := by linarith

include hν hv in
lemma gate_first : ∑ k ∈ Finset.range (N + 1), |dgq y v k| * Em y k ≤ 140 * Zs N y * ν := by
  have hZ := Zs_pos N y
  have h1 : ∑ k ∈ Finset.range (N + 1), |dgq y v k| * Em y k ≤
      20 * ∑ k ∈ Finset.range (N + 1), |vs v k| * LE y k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => dgq_Em_le y v k)
  have h2 : (∑ k ∈ Finset.range (N + 1), |vs v k| * LE y k) ^ 2 ≤
      (∑ k ∈ Finset.range (N + 1), |vs v k| ^ 2) * ∑ k ∈ Finset.range (N + 1), LE y k ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ k ∈ Finset.range (N + 1), |vs v k| ^ 2 ≤ ν ^ 2 := by
    simp only [sq_abs]
    exact (vs_sq_sum v N).trans hv
  have h4 : ∑ k ∈ Finset.range (N + 1), LE y k ^ 2 ≤ (7 * Zs N y) ^ 2 := by
    calc ∑ k ∈ Finset.range (N + 1), LE y k ^ 2
        ≤ ∑ k ∈ Finset.range (N + 1), 7 * Zs N y * LE y k := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have := LE_le N y hk'
          have := LE_nonneg y k
          nlinarith
      _ = 7 * Zs N y * ∑ k ∈ Finset.range (N + 1), LE y k := by rw [Finset.mul_sum]
      _ ≤ 7 * Zs N y * (7 * Zs N y) :=
          mul_le_mul_of_nonneg_left (LE_sum N y) (by positivity)
      _ = (7 * Zs N y) ^ 2 := by ring
  have h5 : (∑ k ∈ Finset.range (N + 1), |vs v k| * LE y k) ^ 2 ≤ (7 * Zs N y * ν) ^ 2 := by
    calc _ ≤ _ := h2
      _ ≤ ν ^ 2 * (7 * Zs N y) ^ 2 :=
          mul_le_mul h3 h4 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
      _ = (7 * Zs N y * ν) ^ 2 := by ring
  have h6 := abs_le_of_sq_le_sq h5 (by positivity)
  have h7 := le_abs_self (∑ k ∈ Finset.range (N + 1), |vs v k| * LE y k)
  linarith

include hv in
lemma gate_second :
    ∑ k ∈ Finset.range (N + 1), |ddgq y v k| * Em y k ≤ 4032 * Zs N y * ν ^ 2 := by
  have hZ := Zs_pos N y
  calc ∑ k ∈ Finset.range (N + 1), |ddgq y v k| * Em y k
      ≤ ∑ k ∈ Finset.range (N + 1), 4032 * Zs N y * vs v k ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        exact ddgq_Em_le N y v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = 4032 * Zs N y * ∑ k ∈ Finset.range (N + 1), vs v k ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4032 * Zs N y * ν ^ 2 :=
        mul_le_mul_of_nonneg_left ((vs_sq_sum v N).trans hv) (by positivity)

include hν hv hΓ0 hΓ in
lemma dZ_abs : |dZ N y v| ≤ (140 + Γ) * ν * Zs N y := by
  have hZ := Zs_pos N y
  unfold dZ
  calc |∑ k ∈ Finset.range (N + 1), da y v k|
      ≤ ∑ k ∈ Finset.range (N + 1), |da y v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), (|dgq y v k| * Em y k + Γ * ν * am y k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hd := dcost_abs N y v ν Γ hν hv hΓ0 hΓ hk'
        have hE := (Em_pos y k).le
        have hg := gq_nonneg y k
        unfold da am
        rw [abs_mul, abs_of_nonneg hE]
        have h1 : |dgq y v k - gq y k * dcost y v k| ≤ |dgq y v k| + gq y k * (Γ * ν) := by
          have := abs_sub (dgq y v k) (gq y k * dcost y v k)
          rw [abs_mul, abs_of_nonneg hg] at this
          nlinarith [mul_le_mul_of_nonneg_left hd hg]
        nlinarith [mul_le_mul_of_nonneg_right h1 hE]
    _ = ∑ k ∈ Finset.range (N + 1), |dgq y v k| * Em y k + Γ * ν * Zs N y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ ≤ 140 * Zs N y * ν + Γ * ν * Zs N y := by
        linarith [gate_first N y v ν hν hv]
    _ = (140 + Γ) * ν * Zs N y := by ring

include hν hv hΓ0 hΓ in
lemma ddZ_abs : |ddZ N y v| ≤ (4449 + 280 * Γ + Γ ^ 2) * ν ^ 2 * Zs N y := by
  have hZ := Zs_pos N y
  unfold ddZ
  calc |∑ k ∈ Finset.range (N + 1), dda y v k|
      ≤ ∑ k ∈ Finset.range (N + 1), |dda y v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), (|ddgq y v k| * Em y k +
          2 * (Γ * ν) * (|dgq y v k| * Em y k) + (Γ ^ 2 * ν ^ 2 + 417 * ν ^ 2) * am y k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hd := dcost_abs N y v ν Γ hν hv hΓ0 hΓ hk'
        have hdd := ddcost_abs N y v ν hv hk'
        have hE := (Em_pos y k).le
        have hg := gq_nonneg y k
        have hd2 : dcost y v k ^ 2 ≤ (Γ * ν) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        unfold dda am
        rw [abs_mul, abs_of_nonneg hE]
        have h1 : |ddgq y v k - 2 * dgq y v k * dcost y v k +
            gq y k * (dcost y v k ^ 2 - ddcost y v k)| ≤
            |ddgq y v k| + 2 * (Γ * ν) * |dgq y v k| +
              gq y k * (Γ ^ 2 * ν ^ 2 + 417 * ν ^ 2) := by
          have ha := abs_add_three (ddgq y v k) (-(2 * dgq y v k * dcost y v k))
            (gq y k * (dcost y v k ^ 2 - ddcost y v k))
          have hb : |-(2 * dgq y v k * dcost y v k)| ≤ 2 * (Γ * ν) * |dgq y v k| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (dgq y v k))]
          have hc : |gq y k * (dcost y v k ^ 2 - ddcost y v k)| ≤
              gq y k * (Γ ^ 2 * ν ^ 2 + 417 * ν ^ 2) := by
            rw [abs_mul, abs_of_nonneg hg]
            apply mul_le_mul_of_nonneg_left _ hg
            have := abs_sub (dcost y v k ^ 2) (ddcost y v k)
            rw [abs_of_nonneg (sq_nonneg (dcost y v k))] at this
            nlinarith
          have e : ddgq y v k - 2 * dgq y v k * dcost y v k +
              gq y k * (dcost y v k ^ 2 - ddcost y v k) =
              ddgq y v k + -(2 * dgq y v k * dcost y v k) +
                gq y k * (dcost y v k ^ 2 - ddcost y v k) := by ring
          rw [e]
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hE]
    _ = ∑ k ∈ Finset.range (N + 1), |ddgq y v k| * Em y k +
          2 * (Γ * ν) * ∑ k ∈ Finset.range (N + 1), |dgq y v k| * Em y k +
          (Γ ^ 2 * ν ^ 2 + 417 * ν ^ 2) * Zs N y := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
    _ ≤ 4032 * Zs N y * ν ^ 2 + 2 * (Γ * ν) * (140 * Zs N y * ν) +
          (Γ ^ 2 * ν ^ 2 + 417 * ν ^ 2) * Zs N y := by
        have h1 := gate_second N y v ν hv
        have h2 := gate_first N y v ν hν hv
        have h3 : 0 ≤ 2 * (Γ * ν) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    _ = (4449 + 280 * Γ + Γ ^ 2) * ν ^ 2 * Zs N y := by ring

include hν hv hΓ0 hΓ in
lemma dsoft_abs : |dsoft N y v| ≤ 8 * (140 + Γ) * ν := by
  have hZ := Zs_pos N y
  have h := dZ_abs N y v ν Γ hν hv hΓ0 hΓ
  unfold dsoft
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_div, abs_of_pos hZ]
  have : |dZ N y v| / Zs N y ≤ (140 + Γ) * ν := by
    rw [div_le_iff₀ hZ]; exact h
  linarith

include hν hv hΓ0 hΓ in
lemma ddsoft_abs :
    |ddsoft N y v| ≤ 8 * (4449 + 280 * Γ + Γ ^ 2 + (140 + Γ) ^ 2) * ν ^ 2 := by
  have hZ := Zs_pos N y
  have h1 := dZ_abs N y v ν Γ hν hv hΓ0 hΓ
  have h2 := ddZ_abs N y v ν Γ hν hv hΓ0 hΓ
  have h3 : |dZ N y v / Zs N y| ≤ (140 + Γ) * ν := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]; exact h1
  have h4 : |ddZ N y v / Zs N y| ≤ (4449 + 280 * Γ + Γ ^ 2) * ν ^ 2 := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]; exact h2
  have h5 : (dZ N y v / Zs N y) ^ 2 ≤ ((140 + Γ) * ν) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  unfold ddsoft
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h6 := abs_sub (ddZ N y v / Zs N y) ((dZ N y v / Zs N y) ^ 2)
  rw [abs_of_nonneg (sq_nonneg (dZ N y v / Zs N y))] at h6
  nlinarith

end bounds

end LongTails.Proofs.AgingChainUpper
