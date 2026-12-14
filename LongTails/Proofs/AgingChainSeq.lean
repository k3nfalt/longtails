import LongTails.Proofs.AgingChainSpread

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainSeq

open LongTails.Proofs.AbcChainProfiles (pos pos_nonneg pos_of_nonneg pos_of_nonpos)
open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine LongTails.Proofs.AgingChainUpper
open LongTails.Proofs.AgingChainHeavy

open Classical

def delta (i : ℕ) : ℕ → ℝ := fun j => if j = i then 1 else 0

lemma dcost_delta (y : ℕ → ℝ) (i k : ℕ) :
    dcost y (delta i) k = if i < k then dtau (y i) (k - i) else 0 := by
  unfold dcost delta
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

lemma dgq_delta_nonneg (y : ℕ → ℝ) (i k : ℕ) : 0 ≤ dgq y (delta i) k := by
  unfold dgq delta
  split_ifs
  · exact le_rfl
  · have := dgate_nonneg (y (k - 2)); linarith
  · simp

lemma da_delta_ge (y : ℕ → ℝ) (i k : ℕ) :
    (if i < k then am y k * gs y i k else 0) ≤ da y (delta i) k := by
  unfold da
  rw [dcost_delta]
  have hE := (Em_pos y k).le
  have hd := dgq_delta_nonneg y i k
  have hg := gq_nonneg y k
  split_ifs with h
  · unfold am gs
    nlinarith [mul_nonneg hd hE]
  · simp only [mul_zero, sub_zero]
    exact mul_nonneg hd hE

lemma dsoft_delta_le (N : ℕ) (y : ℕ → ℝ) (i : ℕ) : dsoft N y (delta i) ≤ -Gi N y i := by
  have hZ := Zs_pos N y
  unfold dsoft Gi dZ
  have h : ∑ k ∈ Finset.range (N + 1), (if i < k then pk N y k * gs y i k else 0) ≤
      (∑ k ∈ Finset.range (N + 1), da y (delta i) k) / Zs N y := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k _
    have hd := da_delta_ge y i k
    rw [le_div_iff₀ hZ]
    refine le_trans (le_of_eq ?_) hd
    unfold pk
    split_ifs
    · field_simp
    · simp
  linarith

lemma dtau_mul_le (y : ℝ) (m : ℕ) : -dtau y m * y ≤ 1 := by
  have hd := dtau_nonpos y m
  rcases le_or_gt y 0 with hy | hy
  · nlinarith
  · have hy' : -(1 / 64) ≤ y := by linarith
    have hp := sc_pos m
    unfold dtau
    rw [clamp_of_ge hy', dclamp_of_ge hy', dDp_eq]
    set v := y / sc m with hv
    have hv0 : 0 < v := div_pos hy hp
    have e : -(-(3 * pos (1 - v) ^ 2) * 1 / sc m) * y = 3 * pos (1 - v) ^ 2 * v := by
      rw [hv]; field_simp
    rw [e]
    rcases le_or_gt 1 v with h1 | h1
    · rw [pos_of_nonpos (by linarith)]; norm_num
    · rw [pos_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (1 - 3 * v)) (by linarith : (0 : ℝ) ≤ 4 - 3 * v)]

lemma dcost_self_ge (y : ℕ → ℝ) (k : ℕ) : -(k : ℝ) ≤ dcost y y k := by
  unfold dcost
  have h : ∑ _i ∈ Finset.range k, (-(1 : ℝ)) ≤ ∑ i ∈ Finset.range k, dtau (y i) (k - i) * y i := by
    apply Finset.sum_le_sum
    intro i _
    have := dtau_mul_le (y i) (k - i)
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

lemma dgq_self_le (y : ℕ → ℝ) (k : ℕ) : dgq y y k * Em y k ≤ 5 * AgingChainUpper.LE y k := by
  unfold dgq AgingChainUpper.LE
  have hE := (Em_pos y k).le
  by_cases hk : k < 2
  · rw [ifPos hk]
    simp only [zero_mul]
    split_ifs
    · linarith
    · norm_num
  · rw [ifNeg hk]
    by_cases hl : Low y k
    · rw [ifPos hl]
      have hy := hl.2
      have hd0 := dgate_nonneg (y (k - 2))
      have hd1 := dgate_le (y (k - 2))
      rcases le_or_gt (y (k - 2)) (1 / 8) with h8 | h8
      · rw [dgate_of_le h8]; simp only [zero_mul]; linarith
      · have : dgate (y (k - 2)) * y (k - 2) ≤ 5 := by nlinarith
        nlinarith
    · have hy : 1 / 4 ≤ y (k - 2) := by
        by_contra hc
        exact hl ⟨by omega, lt_of_not_ge hc⟩
      rw [ifNeg hl, dgate_of_ge hy]
      simp

lemma dsoft_self_ge (N : ℕ) (y : ℕ → ℝ) : -(8 * (35 + (N : ℝ))) ≤ dsoft N y y := by
  have hZ := Zs_pos N y
  have h : dZ N y y ≤ (35 + (N : ℝ)) * Zs N y := by
    unfold dZ
    calc ∑ k ∈ Finset.range (N + 1), da y y k
        ≤ ∑ k ∈ Finset.range (N + 1), (5 * AgingChainUpper.LE y k + (N : ℝ) * am y k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := dgq_self_le y k
          have h2 := dcost_self_ge y k
          have hE := (Em_pos y k).le
          have hg := gq_nonneg y k
          have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk'
          unfold da am
          have h3 : -(gq y k * dcost y y k) ≤ gq y k * (N : ℝ) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h3 hE]
      _ = 5 * ∑ k ∈ Finset.range (N + 1), AgingChainUpper.LE y k + (N : ℝ) * Zs N y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ 5 * (7 * Zs N y) + (N : ℝ) * Zs N y := by
          linarith [LE_sum N y]
      _ = (35 + (N : ℝ)) * Zs N y := by ring
  unfold dsoft
  have : dZ N y y / Zs N y ≤ 35 + (N : ℝ) := by
    rw [div_le_iff₀ hZ]; exact h
  linarith

section agree

variable (y y' : ℕ → ℝ) (m : ℕ) (h1 : ∀ i, i ≤ m → y i = y' i)
  (h2 : ∀ i, m ≤ i → y i ≤ 1 / 8) (h2' : ∀ i, m ≤ i → y' i ≤ 1 / 8)

include h1 in
lemma cost_agree {k : ℕ} (hk : k ≤ m + 1) : cost y k = cost y' k := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h1 i (by omega)]

include h1 in
lemma dcost_agree (v : ℕ → ℝ) {k : ℕ} (hk : k ≤ m + 1) : dcost y v k = dcost y' v k := by
  unfold dcost
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h1 i (by omega)]

include h1 h2 h2' in
lemma am_agree (k : ℕ) : am y k = am y' k := by
  unfold am
  by_cases hk : k ≤ m + 1
  · have hg : gq y k = gq y' k := by
      unfold gq
      split_ifs
      · rfl
      · rw [h1 (k - 2) (by omega)]
    have hE : Em y k = Em y' k := by
      unfold Em; rw [cost_agree y y' m h1 hk]
    rw [hg, hE]
  · have hg : gq y k = 0 := by
      unfold gq
      rw [ifNeg (by omega)]
      exact gate_of_le (h2 (k - 2) (by omega))
    have hg' : gq y' k = 0 := by
      unfold gq
      rw [ifNeg (by omega)]
      exact gate_of_le (h2' (k - 2) (by omega))
    rw [hg, hg', zero_mul, zero_mul]

include h1 h2 h2' in
lemma da_agree (v : ℕ → ℝ) (k : ℕ) : da y v k = da y' v k := by
  unfold da
  by_cases hk : k ≤ m + 1
  · have hg : gq y k = gq y' k := by
      unfold gq
      split_ifs
      · rfl
      · rw [h1 (k - 2) (by omega)]
    have hdg : dgq y v k = dgq y' v k := by
      unfold dgq
      split_ifs
      · rfl
      · rw [h1 (k - 2) (by omega)]
    have hE : Em y k = Em y' k := by
      unfold Em; rw [cost_agree y y' m h1 hk]
    rw [hg, hdg, hE, dcost_agree y y' m h1 v hk]
  · have hg : gq y k = 0 := by
      unfold gq
      rw [ifNeg (by omega)]
      exact gate_of_le (h2 (k - 2) (by omega))
    have hg' : gq y' k = 0 := by
      unfold gq
      rw [ifNeg (by omega)]
      exact gate_of_le (h2' (k - 2) (by omega))
    have hdg : dgq y v k = 0 := by
      unfold dgq
      rw [ifNeg (by omega), dgate_of_le (h2 (k - 2) (by omega)), zero_mul]
    have hdg' : dgq y' v k = 0 := by
      unfold dgq
      rw [ifNeg (by omega), dgate_of_le (h2' (k - 2) (by omega)), zero_mul]
    rw [hg, hg', hdg, hdg']
    simp

include h1 h2 h2' in
lemma Zs_agree (N : ℕ) : Zs N y = Zs N y' := by
  unfold Zs
  exact Finset.sum_congr rfl (fun k _ => am_agree y y' m h1 h2 h2' k)

include h1 h2 h2' in
lemma soft_agree (N : ℕ) : soft N y = soft N y' := by
  unfold soft; rw [Zs_agree y y' m h1 h2 h2' N]

include h1 h2 h2' in
lemma dsoft_agree (N : ℕ) (v : ℕ → ℝ) : dsoft N y v = dsoft N y' v := by
  unfold dsoft dZ
  rw [Zs_agree y y' m h1 h2 h2' N]
  congr 3
  exact Finset.sum_congr rfl (fun k _ => da_agree y y' m h1 h2 h2' v k)

end agree

lemma da_delta_zero (y : ℕ → ℝ) (m i : ℕ) (hi : m < i) (h2 : ∀ j, m ≤ j → y j ≤ 1 / 8) (k : ℕ) :
    da y (delta i) k = 0 := by
  unfold da
  rw [dcost_delta]
  by_cases hk : i < k
  · have hg : gq y k = 0 := by
      unfold gq
      rw [ifNeg (by omega)]
      exact gate_of_le (h2 (k - 2) (by omega))
    have hdg : dgq y (delta i) k = 0 := by
      unfold dgq
      rw [ifNeg (by omega), dgate_of_le (h2 (k - 2) (by omega)), zero_mul]
    rw [hg, hdg]; simp
  · rw [ifNeg hk]
    have hdg : dgq y (delta i) k = 0 := by
      unfold dgq delta
      split_ifs with h1 h3
      · rfl
      · omega
      · simp
    rw [hdg]; simp

lemma dsoft_delta_zero (N : ℕ) (y : ℕ → ℝ) (m i : ℕ) (hi : m < i)
    (h2 : ∀ j, m ≤ j → y j ≤ 1 / 8) : dsoft N y (delta i) = 0 := by
  unfold dsoft dZ
  rw [Finset.sum_congr rfl (fun k _ => da_delta_zero y m i hi h2 k)]
  simp

end LongTails.Proofs.AgingChainSeq
