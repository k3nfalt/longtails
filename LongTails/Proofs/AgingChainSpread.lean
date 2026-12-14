import LongTails.Proofs.AgingChainShell

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainSpread

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine LongTails.Proofs.AgingChainUpper
open LongTails.Proofs.AgingChainHeavy LongTails.Proofs.AgingChainShell

open Classical

lemma pk_le_one (N : ℕ) (y : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) : pk N y k ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => pk N y k) (fun k _ => pk_nonneg N y k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [pk_sum] at h
  exact h

lemma exists_start (N : ℕ) (y : ℕ → ℝ) :
    ∃ k, k ≤ N ∧ 1 / (4 * ((N : ℝ) + 1)) ≤ pk N y k := by
  by_contra hc
  push Not at hc
  have h : ∑ k ∈ Finset.range (N + 1), pk N y k ≤
      ∑ _k ∈ Finset.range (N + 1), 1 / (4 * ((N : ℝ) + 1)) :=
    Finset.sum_le_sum (fun k hk => (hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le)
  rw [pk_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have e : ((N + 1 : ℕ) : ℝ) * (1 / (4 * ((N : ℝ) + 1))) = 1 / 4 := by
    push_cast
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp
  rw [e] at h
  norm_num at h

noncomputable def start (N : ℕ) (y : ℕ → ℝ) : ℕ := Nat.find (exists_start N y)

lemma start_le (N : ℕ) (y : ℕ → ℝ) : start N y ≤ N := (Nat.find_spec (exists_start N y)).1

lemma start_mass (N : ℕ) (y : ℕ → ℝ) : 1 / (4 * ((N : ℝ) + 1)) ≤ pk N y (start N y) :=
  (Nat.find_spec (exists_start N y)).2

lemma start_min (N : ℕ) (y : ℕ → ℝ) {k : ℕ} (hk : k < start N y) :
    pk N y k < 1 / (4 * ((N : ℝ) + 1)) := by
  have h := Nat.find_min (exists_start N y) hk
  push Not at h
  exact h (by have := start_le N y; omega)

lemma below_mass (N : ℕ) (y : ℕ → ℝ) :
    ∑ k ∈ Finset.range (start N y), pk N y k ≤ 1 / 4 := by
  have h : ∑ k ∈ Finset.range (start N y), pk N y k ≤
      ∑ _k ∈ Finset.range (start N y), 1 / (4 * ((N : ℝ) + 1)) :=
    Finset.sum_le_sum (fun k hk => (start_min N y (Finset.mem_range.mp hk)).le)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  refine h.trans ?_
  have hs : ((start N y : ℕ) : ℝ) ≤ N := by exact_mod_cast start_le N y
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

lemma cost_gap (N : ℕ) (y : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) (hg : gq y k = 1) :
    ((k : ℝ) - start N y) / 8 - Real.log (4 * ((N : ℝ) + 1)) ≤ cost y k - cost y (start N y) := by
  have hZ := Zs_pos N y
  have hNpos : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
  have h1 := start_mass N y
  have h2 := pk_le_one N y hk
  unfold pk at h1 h2
  rw [div_le_one hZ] at h2
  rw [le_div_iff₀ hZ] at h1
  have h3 : am y (start N y) ≤ Em y (start N y) := by
    unfold am
    have := gq_le_one y (start N y)
    have := (Em_pos y (start N y)).le
    nlinarith
  have h4 : am y k = Em y k := by unfold am; rw [hg, one_mul]
  rw [h4] at h2
  have h5 : Em y k ≤ 4 * ((N : ℝ) + 1) * Em y (start N y) := by
    have h6 : Zs N y ≤ 4 * ((N : ℝ) + 1) * Em y (start N y) := by
      have h7 : 1 / (4 * ((N : ℝ) + 1)) * Zs N y ≤ Em y (start N y) := h1.trans h3
      rw [one_div, inv_mul_le_iff₀ hNpos] at h7
      exact h7
    exact h2.trans h6
  unfold Em at h5
  have h8 : Real.exp ((k : ℝ) / 8 - cost y k) ≤
      Real.exp (Real.log (4 * ((N : ℝ) + 1)) + ((start N y : ℝ) / 8 - cost y (start N y))) := by
    rw [Real.exp_add, Real.exp_log hNpos]
    exact h5
  have h9 := Real.exp_le_exp.mp h8
  linarith

noncomputable def qk (N : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ := if k ≤ N then pk N y k else 0

lemma qk_nonneg (N : ℕ) (y : ℕ → ℝ) (k : ℕ) : 0 ≤ qk N y k := by
  unfold qk; split_ifs
  · exact pk_nonneg N y k
  · exact le_rfl

noncomputable def mu (N : ℕ) (y : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (start N y) (start N y + L), qk N y k

lemma mu_top (N : ℕ) (y : ℕ → ℝ) {L : ℕ} (hL : N < start N y + L) : 3 / 4 ≤ mu N y L := by
  have ha := start_le N y
  have h1 := Finset.sum_range_add_sum_Ico (fun k => pk N y k) (show start N y ≤ N + 1 by omega)
  rw [pk_sum] at h1
  have h2 := below_mass N y
  have h3 : ∑ k ∈ Finset.Ico (start N y) (N + 1), pk N y k =
      ∑ k ∈ Finset.Ico (start N y) (N + 1), qk N y k := by
    apply Finset.sum_congr rfl
    intro k hk
    have := (Finset.mem_Ico.mp hk).2
    unfold qk
    rw [ifPos (by omega)]
  have h4 : ∑ k ∈ Finset.Ico (start N y) (N + 1), qk N y k ≤ mu N y L := by
    unfold mu
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have := Finset.mem_Ico.mp hk
      exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
    · intro k _ _; exact qk_nonneg N y k
  linarith

lemma mu_shell (N : ℕ) (y : ℕ → ℝ) (L : ℕ) :
    mu N y (2 * L) - mu N y L =
      ∑ k ∈ Finset.Ico (start N y + L) (start N y + 2 * L), qk N y k := by
  unfold mu
  have h := Finset.sum_Ico_consecutive (fun k => qk N y k)
    (show start N y ≤ start N y + L by omega) (show start N y + L ≤ start N y + 2 * L by omega)
  linarith

lemma exists_shell (N : ℕ) (y : ℕ → ℝ) (X J : ℕ) (hJ : 0 < J) (h0 : mu N y X < 1 / 4)
    (hT : 3 / 4 ≤ mu N y (X * 2 ^ J)) :
    ∃ j < J, 1 / (2 * (J : ℝ)) ≤
      ∑ k ∈ Finset.Ico (start N y + X * 2 ^ j) (start N y + 2 * (X * 2 ^ j)), qk N y k := by
  by_contra hc
  push Not at hc
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have htel : ∑ j ∈ Finset.range J, (mu N y (X * 2 ^ (j + 1)) - mu N y (X * 2 ^ j)) =
      mu N y (X * 2 ^ J) - mu N y (X * 2 ^ 0) :=
    Finset.sum_range_sub (fun j => mu N y (X * 2 ^ j)) J
  have hle : ∑ j ∈ Finset.range J, (mu N y (X * 2 ^ (j + 1)) - mu N y (X * 2 ^ j)) ≤
      ∑ _j ∈ Finset.range J, 1 / (2 * (J : ℝ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have e : X * 2 ^ (j + 1) = 2 * (X * 2 ^ j) := by ring
    rw [e, mu_shell]
    exact (hc j (Finset.mem_range.mp hj)).le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have e2 : (J : ℝ) * (1 / (2 * (J : ℝ))) = 1 / 2 := by field_simp
  rw [htel, e2] at hle
  simp only [pow_zero, mul_one] at hle
  linarith

noncomputable def X0q (N : ℕ) : ℕ := 16 * ⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ + 128

def Jn (N : ℕ) : ℕ := Nat.log 2 N + 1

theorem spread (N : ℕ) (y : ℕ → ℝ) (hy : ∀ i < N, -(1 / 64) ≤ y i) (hN : 1 ≤ N)
    (hu : y (N - 1) < 1 / 4) :
    min (1 / (256 * (X0q N : ℝ) ^ 2)) (7 / (4 * (Jn N : ℝ) ^ 2)) / SS N ≤
      ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  have hSSpos : 0 < SS N := lt_of_lt_of_le one_pos (SS_ge_one hN)
  have hXpos : (0 : ℝ) < X0q N := by
    have : 0 < X0q N := by unfold X0q; omega
    exact_mod_cast this
  have hJpos : 0 < Jn N := by unfold Jn; omega
  have hJr : (0 : ℝ) < Jn N := by exact_mod_cast hJpos
  set a := start N y with ha
  by_cases h0 : 1 / 4 ≤ mu N y (4 * X0q N)
  · have hex : ∃ k ∈ Finset.Ico a (a + 4 * X0q N), 1 / (16 * (X0q N : ℝ)) ≤ qk N y k := by
      by_contra hc
      push Not at hc
      have hne : (Finset.Ico a (a + 4 * X0q N)).Nonempty :=
        ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by unfold X0q; omega⟩⟩
      have hlt : mu N y (4 * X0q N) <
          ∑ _k ∈ Finset.Ico a (a + 4 * X0q N), 1 / (16 * (X0q N : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne hc
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hlt
      have e : ((a + 4 * X0q N - a : ℕ) : ℝ) * (1 / (16 * (X0q N : ℝ))) = 1 / 4 := by
        rw [Nat.add_sub_cancel_left]
        push_cast
        field_simp
        norm_num
      rw [e] at hlt
      linarith
    obtain ⟨k, _, hk⟩ := hex
    have hpos : (0 : ℝ) < 1 / (16 * (X0q N : ℝ)) := by positivity
    have hkN : k ≤ N := by
      by_contra hc
      unfold qk at hk
      rw [ifNeg hc] at hk
      linarith
    have hpk : 1 / (16 * (X0q N : ℝ)) ≤ pk N y k := by
      unfold qk at hk
      rwa [ifPos hkN] at hk
    have hh := heavy N y hy hN hu (N - k) k (by omega) _ hpos.le hpk
    refine le_trans ?_ hh
    apply div_le_div_of_nonneg_right _ hSSpos.le
    refine (min_le_left _ _).trans (le_of_eq ?_)
    field_simp
    norm_num
  · push Not at h0
    have hNlt : N < 2 ^ Jn N := Nat.lt_pow_succ_log_self (by norm_num) N
    have hX1 : 1 ≤ 4 * X0q N := by unfold X0q; omega
    have htop : 3 / 4 ≤ mu N y (4 * X0q N * 2 ^ Jn N) := by
      apply mu_top
      have : 2 ^ Jn N ≤ 4 * X0q N * 2 ^ Jn N := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨j, _, hj⟩ := exists_shell N y (4 * X0q N) (Jn N) hJpos h0 htop
    set q4 := X0q N * 2 ^ j with hq4
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hq : 128 ≤ q4 := by
      have h1 : 128 ≤ X0q N := by unfold X0q; omega
      calc 128 ≤ X0q N := h1
        _ = X0q N * 1 := (Nat.mul_one _).symm
        _ ≤ X0q N * 2 ^ j := Nat.mul_le_mul_left _ h2j
    have e1 : a + 4 * X0q N * 2 ^ j = a + 4 * q4 := by rw [hq4]; ring
    have e2 : a + 2 * (4 * X0q N * 2 ^ j) = a + 8 * q4 := by rw [hq4]; ring
    rw [e1, e2] at hj
    set M := (Finset.Ico (a + 4 * q4) (a + 8 * q4)).filter (fun k => k ≤ N) with hM
    have hMsum : ∑ k ∈ M, pk N y k = ∑ k ∈ Finset.Ico (a + 4 * q4) (a + 8 * q4), qk N y k := by
      rw [hM, Finset.sum_filter]
      rfl
    have hMmem : ∀ k ∈ M, a + 4 * q4 ≤ k ∧ k < a + 8 * q4 ∧ k ≤ N := by
      intro k hk
      have h := Finset.mem_filter.mp hk
      have h' := Finset.mem_Ico.mp h.1
      exact ⟨h'.1, h'.2, h.2⟩
    have hPpos : 0 < ∑ k ∈ M, pk N y k := by
      rw [hMsum]
      exact lt_of_lt_of_le (by positivity) hj
    have hne : M.Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc] at hPpos
      simp at hPpos
    obtain ⟨k0, hk0⟩ := hne
    have hb0N : a + 4 * q4 ≤ N := by
      have := hMmem k0 hk0
      omega
    have hΓ : Real.log (4 * ((N : ℝ) + 1)) ≤ (q4 : ℝ) / 16 := by
      have h1 : Real.log (4 * ((N : ℝ) + 1)) ≤ ⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ := Nat.le_ceil _
      have h2 : (16 * ⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ : ℕ) ≤ q4 := by
        have h3 : 16 * ⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ ≤ X0q N := by unfold X0q; omega
        calc 16 * ⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ ≤ X0q N := h3
          _ = X0q N * 1 := (Nat.mul_one _).symm
          _ ≤ X0q N * 2 ^ j := Nat.mul_le_mul_left _ h2j
      have h4 : ((16 * ⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ : ℕ) : ℝ) ≤ q4 := by exact_mod_cast h2
      push_cast at h4
      linarith
    have hsb := shell_bound N y hy a (a + 4 * q4) q4 M (Real.log (4 * ((N : ℝ) + 1))) hq rfl hΓ
      hMmem hb0N (fun k _ hkN hg => cost_gap N y hkN hg)
    refine le_trans ?_ hsb
    apply div_le_div_of_nonneg_right _ hSSpos.le
    refine (min_le_right _ _).trans ?_
    have hP : 1 / (2 * (Jn N : ℝ)) ≤ ∑ k ∈ M, pk N y k := by rw [hMsum]; exact hj
    have hP2 : (1 / (2 * (Jn N : ℝ))) ^ 2 ≤ (∑ k ∈ M, pk N y k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hP 2
    have e : 7 / (4 * (Jn N : ℝ) ^ 2) = 7 * (1 / (2 * (Jn N : ℝ))) ^ 2 := by
      field_simp
      norm_num
    rw [e]
    linarith

end LongTails.Proofs.AgingChainSpread
