import LongTails.Proofs.AgingChainHeavy

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainShell

open LongTails.Proofs.AbcChainProfiles (pos pos_nonneg pos_of_nonneg pos_of_nonpos)
open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine LongTails.Proofs.AgingChainUpper
open LongTails.Proofs.AgingChainHeavy

open Classical

lemma gs_eq {y : ℕ → ℝ} {i : ℕ} (hy : -(1 / 64) ≤ y i) (k : ℕ) :
    gs y i k = 3 * pos (1 - y i / sc (k - i)) ^ 2 / sc (k - i) := by
  unfold gs dtau
  rw [clamp_of_ge hy, dclamp_of_ge hy, dDp_eq]
  ring

lemma tau_eq {y : ℝ} (hy : -(1 / 64) ≤ y) (m : ℕ) : tau y m = pos (1 - y / sc m) ^ 3 := by
  unfold tau
  rw [clamp_of_ge hy, Dp_eq]

lemma pos_mono {a b : ℝ} (h : a ≤ b) : pos a ≤ pos b := max_le_max h le_rfl

lemma pos_arg_le {y : ℝ} (hy : -(1 / 64) ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    pos (1 - y / sc m) ≤ 65 / 64 := by
  have hs := one_le_sc hm
  have hp := sc_pos m
  apply max_le _ (by norm_num)
  have : -(1 / 64) ≤ y / sc m := by
    rw [le_div_iff₀ hp]
    rcases le_total 0 y with h | h
    · nlinarith
    · nlinarith
  linarith

lemma pos_age {y : ℝ} (hy : -(1 / 64) ≤ y) {m m' : ℕ} (hm : 1 ≤ m) (hmm : m ≤ m') :
    64 / 65 * pos (1 - y / sc m) ≤ pos (1 - y / sc m') := by
  have hp := sc_pos m
  have hp' := sc_pos m'
  have hmono := sc_mono hmm
  have h0 := pos_nonneg (1 - y / sc m)
  rcases le_total 0 y with h | h
  · have hle : y / sc m' ≤ y / sc m := div_le_div_of_nonneg_left h hp hmono
    have := pos_mono (by linarith : 1 - y / sc m ≤ 1 - y / sc m')
    linarith
  · have h1 : y / sc m' ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hp'.le
    have h2 : 1 ≤ pos (1 - y / sc m') := le_max_of_le_left (by linarith)
    have h3 := pos_arg_le hy hm
    linarith

lemma gs_low_ge {y : ℕ → ℝ} {i : ℕ} (hy : -(1 / 64) ≤ y i) (hlow : y i < 1 / 4) {k : ℕ}
    (hk : i < k) : 27 / 16 / sc (k - i) ≤ gs y i k := by
  have hp := sc_pos (k - i)
  have hs := one_le_sc (m := k - i) (by omega)
  rw [gs_eq hy]
  rw [div_le_div_iff_of_pos_right hp]
  have hv : y i / sc (k - i) ≤ 1 / 4 := by
    rw [div_le_iff₀ hp]
    rcases le_total 0 (y i) with h | h
    · nlinarith
    · nlinarith
  have h1 : 3 / 4 ≤ pos (1 - y i / sc (k - i)) := le_max_of_le_left (by linarith)
  nlinarith

lemma shell_gamma (N : ℕ) (y : ℕ → ℝ) (hy : ∀ i < N, -(1 / 64) ≤ y i) (a b0 q4 : ℕ)
    (M : Finset ℕ) (hq : 128 ≤ q4) (hb0 : b0 = a + 4 * q4)
    (hM : ∀ k ∈ M, b0 ≤ k ∧ k < a + 8 * q4 ∧ k ≤ N) (hb0N : b0 ≤ N)
    (hlow : ∀ b, b0 - q4 ≤ b → b ≤ b0 → y (b - 2) < 1 / 4) :
    1666 * (∑ k ∈ M, pk N y k) ^ 2 ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  set S := Finset.Icc (b0 - q4 - 2) (b0 - 2) with hS
  set w : ℝ := 27 / 16 / sc (6 * q4) with hw
  have hsp := sc_pos (6 * q4)
  have hSmem : ∀ i ∈ S, b0 - q4 - 2 ≤ i ∧ i ≤ b0 - 2 := fun i hi => Finset.mem_Icc.mp hi
  have hacc := acc N y S M (fun _ => w)
    (by
      intro i hi
      have := hSmem i hi
      exact Finset.mem_range.mpr (by omega))
    (by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM k hk).2.2))
    (fun _ _ => by positivity)
    (by
      intro i hi k hk
      have hi' := hSmem i hi
      obtain ⟨hk1, hk2, hk3⟩ := hM k hk
      have hik : i < k := by omega
      refine ⟨hik, ?_⟩
      have hyi := hy i (by omega)
      have hl : y i < 1 / 4 := by
        have := hlow (i + 2) (by omega) (by omega)
        simpa using this
      refine le_trans ?_ (gs_low_ge hyi hl hik)
      rw [hw]
      apply div_le_div_of_nonneg_left (by norm_num) (sc_pos _)
      exact sc_mono (by omega))
  rw [Finset.sum_const, nsmul_eq_mul] at hacc
  have hcard : ((q4 : ℝ) + 1) ≤ (S.card : ℝ) := by
    rw [hS, Nat.card_Icc]
    have : q4 + 1 ≤ b0 - 2 + 1 - (b0 - q4 - 2) := by omega
    exact_mod_cast this
  have hw2 : w ^ 2 = 729 / (4 * (63 + 6 * (q4 : ℝ))) := by
    rw [hw, div_pow, sc_sq]
    push_cast
    field_simp
    ring
  have hq' : (128 : ℝ) ≤ q4 := by exact_mod_cast hq
  have hP2 := sq_nonneg (∑ k ∈ M, pk N y k)
  have h1 : 833 / 32 ≤ (S.card : ℝ) * w ^ 2 := by
    rw [hw2]
    have h2 : 833 / 32 ≤ ((q4 : ℝ) + 1) * (729 / (4 * (63 + 6 * (q4 : ℝ)))) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  calc 1666 * (∑ k ∈ M, pk N y k) ^ 2 = 64 * (∑ k ∈ M, pk N y k) ^ 2 * (833 / 32) := by ring
    _ ≤ 64 * (∑ k ∈ M, pk N y k) ^ 2 * ((S.card : ℝ) * w ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := hacc

lemma shell_alpha (N : ℕ) (y : ℕ → ℝ) (hy : ∀ i < N, -(1 / 64) ≤ y i) (a b c0 q4 : ℕ)
    (M : Finset ℕ) (hq : 128 ≤ q4) (hc0 : c0 = a - 4 * q4) (hb : b ≤ a + 4 * q4)
    (hbN : b ≤ N) (hM : ∀ k ∈ M, a + 4 * q4 ≤ k ∧ k < a + 8 * q4 ∧ k ≤ N)
    (hsum : 5 / 32 * (q4 : ℝ) ≤ ∑ i ∈ Finset.Ico c0 b, tau (y i) (b - i)) :
    7 * (∑ k ∈ M, pk N y k) ^ 2 ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  set S := Finset.Ico c0 b with hS
  set p : ℕ → ℝ := fun i => pos (1 - y i / sc (b - i)) with hp
  set c : ℝ := 3 * (64 / 65) ^ 2 / sc (12 * q4) with hc
  have hsp := sc_pos (12 * q4)
  have hq' : (128 : ℝ) ≤ q4 := by exact_mod_cast hq
  have hSmem : ∀ i ∈ S, c0 ≤ i ∧ i < b := fun i hi => Finset.mem_Ico.mp hi
  have hp0 : ∀ i, 0 ≤ p i := fun i => pos_nonneg _
  have hp1 : ∀ i ∈ S, p i ≤ 65 / 64 := by
    intro i hi
    have := hSmem i hi
    exact pos_arg_le (hy i (by omega)) (by omega)
  have hτ : ∀ i ∈ S, tau (y i) (b - i) = p i ^ 3 := by
    intro i hi
    have := hSmem i hi
    exact tau_eq (hy i (by omega)) _
  have hacc := acc N y S M (fun i => c * p i ^ 2)
    (by
      intro i hi
      have := hSmem i hi
      exact Finset.mem_range.mpr (by omega))
    (by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM k hk).2.2))
    (fun i _ => by have := hp0 i; positivity)
    (by
      intro i hi k hk
      have hi' := hSmem i hi
      obtain ⟨hk1, hk2, hk3⟩ := hM k hk
      have hik : i < k := by omega
      refine ⟨hik, ?_⟩
      have hyi := hy i (by omega)
      rw [gs_eq hyi]
      have hage := pos_age hyi (m := b - i) (m' := k - i) (by omega) (by omega)
      have hsk := sc_pos (k - i)
      have hsm : sc (k - i) ≤ sc (12 * q4) := sc_mono (by omega)
      have h1 : (64 / 65 * p i) ^ 2 ≤ pos (1 - y i / sc (k - i)) ^ 2 :=
        pow_le_pow_left₀ (by have := hp0 i; positivity) hage 2
      have h2 : c * p i ^ 2 = 3 * (64 / 65 * p i) ^ 2 / sc (12 * q4) := by
        rw [hc]; ring
      rw [h2]
      calc 3 * (64 / 65 * p i) ^ 2 / sc (12 * q4)
          ≤ 3 * pos (1 - y i / sc (k - i)) ^ 2 / sc (12 * q4) :=
            div_le_div_of_nonneg_right (by linarith) hsp.le
        _ ≤ 3 * pos (1 - y i / sc (k - i)) ^ 2 / sc (k - i) :=
            div_le_div_of_nonneg_left (by positivity) hsk hsm)
  have hsum3 : 5 / 32 * (q4 : ℝ) ≤ ∑ i ∈ S, p i ^ 3 := by
    rw [← Finset.sum_congr rfl hτ]; exact hsum
  have hsum2 : 2 / 13 * (q4 : ℝ) ≤ ∑ i ∈ S, p i ^ 2 := by
    have h1 : ∑ i ∈ S, p i ^ 3 ≤ ∑ i ∈ S, 65 / 64 * p i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have := hp1 i hi
      have := hp0 i
      nlinarith [sq_nonneg (p i)]
    rw [← Finset.mul_sum] at h1
    linarith
  have hcard : (S.card : ℝ) ≤ 8 * q4 := by
    rw [hS, Nat.card_Ico]
    have : b - c0 ≤ 8 * q4 := by omega
    exact_mod_cast this
  have hcs : (∑ i ∈ S, p i ^ 2 * 1) ^ 2 ≤ (∑ i ∈ S, (p i ^ 2) ^ 2) * ∑ i ∈ S, (1 : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hp4 : 0 ≤ ∑ i ∈ S, (p i ^ 2) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h4 : (q4 : ℝ) / 338 ≤ ∑ i ∈ S, (p i ^ 2) ^ 2 := by
    have h5 : (2 / 13 * (q4 : ℝ)) ^ 2 ≤ (∑ i ∈ S, p i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum2 2
    have h6 : (∑ i ∈ S, p i ^ 2) ^ 2 ≤ (∑ i ∈ S, (p i ^ 2) ^ 2) * (8 * q4) :=
      hcs.trans (mul_le_mul_of_nonneg_left (by simpa using hcard) hp4)
    have hq0 : (0 : ℝ) < q4 := by linarith
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hc2 : c ^ 2 = 9 * (64 / 65) ^ 4 * 64 / (63 + 12 * (q4 : ℝ)) := by
    rw [hc, div_pow, sc_sq]
    push_cast
    field_simp
    norm_num
  have h7 : 7 / 64 ≤ ∑ i ∈ S, (c * p i ^ 2) ^ 2 := by
    have e : ∑ i ∈ S, (c * p i ^ 2) ^ 2 = c ^ 2 * ∑ i ∈ S, (p i ^ 2) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e, hc2]
    have h8 : 9 * (64 / 65) ^ 4 * 64 / (63 + 12 * (q4 : ℝ)) * ((q4 : ℝ) / 338) ≤
        9 * (64 / 65) ^ 4 * 64 / (63 + 12 * (q4 : ℝ)) * ∑ i ∈ S, (p i ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    refine le_trans ?_ h8
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    norm_num
    nlinarith
  have hP2 := sq_nonneg (∑ k ∈ M, pk N y k)
  calc 7 * (∑ k ∈ M, pk N y k) ^ 2 = 64 * (∑ k ∈ M, pk N y k) ^ 2 * (7 / 64) := by ring
    _ ≤ 64 * (∑ k ∈ M, pk N y k) ^ 2 * ∑ i ∈ S, (c * p i ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ _ := hacc

lemma tau_gap_le {y : ℝ} (hy : 0 ≤ y) {m m' : ℕ} (hmm : m ≤ m') (h2 : m' ≤ 2 * m) :
    tau y m' - tau y m ≤ 3 * ((m' : ℝ) - m) / 256 * (-dtau y m' / sc m) := by
  have hy' : -(1 / 64) ≤ y := by linarith
  have hp := sc_pos m
  have hp' := sc_pos m'
  have hmono := sc_mono hmm
  have hsq := sc_sq m
  have hsq' := sc_sq m'
  have hmr : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have h2r : (m' : ℝ) ≤ 2 * m := by exact_mod_cast h2
  have hdt := dtau_nonpos y m'
  have hR : 0 ≤ 3 * ((m' : ℝ) - m) / 256 * (-dtau y m' / sc m) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) hp.le)
  have hdtau : -dtau y m' = -dDp (y / sc m') / sc m' := by
    unfold dtau
    rw [clamp_of_ge hy', dclamp_of_ge hy']
    ring
  unfold tau
  rw [clamp_of_ge hy']
  set a' := y / sc m' with ha'
  set a := y / sc m with ha
  have ht := Dp_tangent a' a
  have hdD := dDp_nonpos a'
  rcases le_or_gt 1 a' with h1 | h1
  · rw [dDp_of_ge h1] at ht
    have hDa := Dp_nonneg a
    rw [Dp_of_ge h1]
    linarith
  · have hylt : y < sc m' := by
      rw [ha', div_lt_one hp'] at h1; exact h1
    have hdiff : sc m' - sc m ≤ ((m' : ℝ) - m) / (128 * sc m) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hgap : a - a' ≤ ((m' : ℝ) - m) / (128 * sc m ^ 2) := by
      have e : a - a' = y * (sc m' - sc m) / (sc m * sc m') := by
        rw [ha, ha']; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : y * (sc m' - sc m) ≤ sc m' * (((m' : ℝ) - m) / (128 * sc m)) :=
        mul_le_mul hylt.le hdiff (by linarith) hp'.le
      have h4 : sc m' * (((m' : ℝ) - m) / (128 * sc m)) * (128 * sc m ^ 2) =
          ((m' : ℝ) - m) * (sc m * sc m') := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 128 * sc m ^ 2)]
    have h23 : 2 * sc m' ≤ 3 * sc m := by
      nlinarith [sq_nonneg (2 * sc m' - 3 * sc m)]
    have h5 : -dDp a' * (a - a') ≤ 3 * ((m' : ℝ) - m) / 256 * (-dtau y m' / sc m) := by
      rw [hdtau]
      have h6 : -dDp a' * (a - a') ≤ -dDp a' * (((m' : ℝ) - m) / (128 * sc m ^ 2)) :=
        mul_le_mul_of_nonneg_left hgap (by linarith)
      refine h6.trans ?_
      have e : 3 * ((m' : ℝ) - m) / 256 * (-dDp a' / sc m' / sc m) =
          -dDp a' * (3 * ((m' : ℝ) - m) / (256 * sc m' * sc m)) := by
        field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmm0 : 0 ≤ (m' : ℝ) - m := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h23 (mul_nonneg hmm0 hp.le)]
    linarith

lemma tau_neg_mono {y : ℝ} (hy : y < 0) {m m' : ℕ} (hmm : m ≤ m') : tau y m' ≤ tau y m := by
  have hp := sc_pos m
  have hp' := sc_pos m'
  have hmono := sc_mono hmm
  have hc : clamp y < 0 := by
    have := clamp_le_max y
    rcases max_cases y (-(1 / 64)) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at this; linarith
    · rw [e] at this; linarith
  unfold tau
  apply Dp_antitone
  rw [div_le_div_iff₀ hp hp']
  nlinarith

lemma gs_later {y : ℕ → ℝ} {i b k : ℕ} (hy0 : 0 ≤ y i) (hib : i < b) (hbk : b ≤ k)
    (h2 : k - i ≤ 2 * (b - i)) : 2 / 3 * gs y i b ≤ gs y i k := by
  have hy' : -(1 / 64) ≤ y i := by linarith
  have hp := sc_pos (b - i)
  have hp' := sc_pos (k - i)
  have hmono := sc_mono (show b - i ≤ k - i by omega)
  have hsq := sc_sq (b - i)
  have hsq' := sc_sq (k - i)
  have h2r : ((k - i : ℕ) : ℝ) ≤ 2 * ((b - i : ℕ) : ℝ) := by exact_mod_cast h2
  have h23 : 2 * sc (k - i) ≤ 3 * sc (b - i) := by
    nlinarith [sq_nonneg (2 * sc (k - i) - 3 * sc (b - i))]
  rw [gs_eq hy', gs_eq hy']
  have hle : y i / sc (k - i) ≤ y i / sc (b - i) := div_le_div_of_nonneg_left hy0 hp hmono
  have hpm := pos_mono (by linarith : 1 - y i / sc (b - i) ≤ 1 - y i / sc (k - i))
  have h0 := pos_nonneg (1 - y i / sc (b - i))
  have hsqp : pos (1 - y i / sc (b - i)) ^ 2 ≤ pos (1 - y i / sc (k - i)) ^ 2 :=
    pow_le_pow_left₀ h0 hpm 2
  rw [← mul_div_assoc, div_le_div_iff₀ hp hp']
  nlinarith [mul_le_mul_of_nonneg_left h23 (sq_nonneg (pos (1 - y i / sc (b - i)))),
    mul_le_mul_of_nonneg_right hsqp hp.le, sq_nonneg (pos (1 - y i / sc (k - i)))]

lemma shell_beta (N : ℕ) (y : ℕ → ℝ) (a b c0 q4 : ℕ)
    (M : Finset ℕ) (hq : 128 ≤ q4) (hc0 : c0 = a - 4 * q4) (hab : a + 3 * q4 ≤ b)
    (hb : b ≤ a + 4 * q4) (hbN : b ≤ N)
    (hM : ∀ k ∈ M, a + 4 * q4 ≤ k ∧ k < a + 8 * q4 ∧ k ≤ N)
    (hsum : 5 / 32 * (q4 : ℝ) ≤
      ∑ i ∈ Finset.range c0, (tau (y i) (b - i) - tau (y i) (a - i))) :
    316 * (∑ k ∈ M, pk N y k) ^ 2 / SS N ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  have hq' : (128 : ℝ) ≤ q4 := by exact_mod_cast hq
  have haN : a ≤ N := by omega
  have hSSpos : 0 < SS N := lt_of_lt_of_le one_pos (SS_ge_one (by omega))
  set O := (Finset.range c0).filter (fun i => 0 ≤ y i) with hO
  have hOmem : ∀ i ∈ O, i < c0 ∧ 0 ≤ y i := by
    intro i hi
    have := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp this.1, this.2⟩
  have hterm : ∀ i ∈ Finset.range c0, tau (y i) (b - i) - tau (y i) (a - i) ≤
      if 0 ≤ y i then 3 * (4 * (q4 : ℝ)) / 256 * (gs y i b / sc (a - i)) else 0 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h0 : 0 ≤ y i
    · rw [ifPos h0]
      have hg := tau_gap_le h0 (m := a - i) (m' := b - i) (by omega) (by omega)
      have hbi : ((b - i : ℕ) : ℝ) = (b : ℝ) - i := Nat.cast_sub (by omega)
      have hai : ((a - i : ℕ) : ℝ) = (a : ℝ) - i := Nat.cast_sub (by omega)
      have hbr : (b : ℝ) ≤ a + 4 * q4 := by exact_mod_cast hb
      have hcast : ((b - i : ℕ) : ℝ) - ((a - i : ℕ) : ℝ) ≤ 4 * (q4 : ℝ) := by
        rw [hbi, hai]; linarith
      have hgs : 0 ≤ gs y i b / sc (a - i) := div_nonneg (gs_nonneg y i b) (sc_pos _).le
      refine hg.trans ?_
      unfold gs at hgs ⊢
      nlinarith
    · rw [ifNeg h0]
      have := tau_neg_mono (lt_of_not_ge h0) (show a - i ≤ b - i by omega)
      linarith
  have h1 : 5 / 32 * (q4 : ℝ) ≤ 3 * (4 * (q4 : ℝ)) / 256 * ∑ i ∈ O, gs y i b / sc (a - i) := by
    rw [Finset.mul_sum, hO, Finset.sum_filter]
    exact hsum.trans (Finset.sum_le_sum hterm)
  have h2 : 10 / 3 ≤ ∑ i ∈ O, gs y i b / sc (a - i) := by
    have hq0 : (0 : ℝ) < q4 := by linarith
    by_contra hc
    push Not at hc
    have : 3 * (4 * (q4 : ℝ)) / 256 * ∑ i ∈ O, gs y i b / sc (a - i) <
        3 * (4 * (q4 : ℝ)) / 256 * (10 / 3) :=
      mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith
  have hcs : (∑ i ∈ O, gs y i b * (1 / sc (a - i))) ^ 2 ≤
      (∑ i ∈ O, gs y i b ^ 2) * ∑ i ∈ O, (1 / sc (a - i)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e1 : ∑ i ∈ O, gs y i b * (1 / sc (a - i)) = ∑ i ∈ O, gs y i b / sc (a - i) := by
    apply Finset.sum_congr rfl; intro i _; ring
  have hSSa : ∑ i ∈ O, (1 / sc (a - i)) ^ 2 ≤ SS N := by
    have h3 : ∑ i ∈ O, (1 / sc (a - i)) ^ 2 ≤ ∑ i ∈ Finset.range a, (1 / sc (a - i)) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have := hOmem i hi
        exact Finset.mem_range.mpr (by omega)
      · intro _ _ _; positivity
    have e : ∑ i ∈ Finset.range a, (1 / sc (a - i)) ^ 2 = SS a := by
      rw [← inv_sq_reflect]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow, one_pow]
    rw [e] at h3
    exact h3.trans (SS_mono haN)
  have hg2 : 0 ≤ ∑ i ∈ O, gs y i b ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h4 : (10 / 3 : ℝ) ^ 2 ≤ (∑ i ∈ O, gs y i b ^ 2) * SS N := by
    rw [e1] at hcs
    exact (pow_le_pow_left₀ (by norm_num) h2 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hSSa hg2))
  have hacc := acc N y O M (fun i => 2 / 3 * gs y i b)
    (by
      intro i hi
      have := hOmem i hi
      exact Finset.mem_range.mpr (by omega))
    (by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM k hk).2.2))
    (fun i _ => by have := gs_nonneg y i b; positivity)
    (by
      intro i hi k hk
      obtain ⟨hic, hy0⟩ := hOmem i hi
      obtain ⟨hk1, hk2, hk3⟩ := hM k hk
      exact ⟨by omega, gs_later hy0 (by omega) (by omega) (by omega)⟩)
  have e2 : ∑ i ∈ O, (2 / 3 * gs y i b) ^ 2 = 4 / 9 * ∑ i ∈ O, gs y i b ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e2] at hacc
  rw [div_le_iff₀ hSSpos]
  have hP2 := sq_nonneg (∑ k ∈ M, pk N y k)
  calc 316 * (∑ k ∈ M, pk N y k) ^ 2
      ≤ 64 * (∑ k ∈ M, pk N y k) ^ 2 * (4 / 9 * (10 / 3 : ℝ) ^ 2) := by nlinarith
    _ ≤ 64 * (∑ k ∈ M, pk N y k) ^ 2 * (4 / 9 * ((∑ i ∈ O, gs y i b ^ 2) * SS N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 64 * (∑ k ∈ M, pk N y k) ^ 2 * (4 / 9 * ∑ i ∈ O, gs y i b ^ 2) * SS N := by ring
    _ ≤ (∑ i ∈ Finset.range N, Gi N y i ^ 2) * SS N := mul_le_mul_of_nonneg_right hacc hSSpos.le

theorem shell_bound (N : ℕ) (y : ℕ → ℝ) (hy : ∀ i < N, -(1 / 64) ≤ y i) (a b0 q4 : ℕ)
    (M : Finset ℕ) (Γc : ℝ) (hq : 128 ≤ q4) (hb0 : b0 = a + 4 * q4) (hΓ : Γc ≤ (q4 : ℝ) / 16)
    (hM : ∀ k ∈ M, b0 ≤ k ∧ k < a + 8 * q4 ∧ k ≤ N) (hb0N : b0 ≤ N)
    (hgap : ∀ k, a < k → k ≤ N → gq y k = 1 →
      ((k : ℝ) - a) / 8 - Γc ≤ cost y k - cost y a) :
    7 * (∑ k ∈ M, pk N y k) ^ 2 / SS N ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  have hSS := SS_ge_one (show 1 ≤ N by omega)
  have hSSpos : 0 < SS N := lt_of_lt_of_le one_pos hSS
  have hP2 := sq_nonneg (∑ k ∈ M, pk N y k)
  have weaken : ∀ c : ℝ, 7 ≤ c → c * (∑ k ∈ M, pk N y k) ^ 2 ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 →
      7 * (∑ k ∈ M, pk N y k) ^ 2 / SS N ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
    intro c hc h
    refine le_trans ?_ h
    rw [div_le_iff₀ hSSpos]
    nlinarith [mul_nonneg hP2 (by linarith : (0 : ℝ) ≤ c)]
  by_cases hγ : ∀ b, b0 - q4 ≤ b → b ≤ b0 → y (b - 2) < 1 / 4
  · exact weaken 1666 (by norm_num) (shell_gamma N y hy a b0 q4 M hq hb0 hM hb0N hγ)
  · push Not at hγ
    obtain ⟨b, hb1, hb2, hyb⟩ := hγ
    have hgq : gq y b = 1 := by
      unfold gq
      split_ifs
      · rfl
      · exact gate_of_ge hyb
    have hab : a < b := by omega
    have hbN : b ≤ N := by omega
    have hg := hgap b hab hbN hgq
    have hq' : (128 : ℝ) ≤ q4 := by exact_mod_cast hq
    have hba : 3 * (q4 : ℝ) ≤ (b : ℝ) - a := by
      have : a + 3 * q4 ≤ b := by omega
      have h : ((a + 3 * q4 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
      push_cast at h
      linarith
    have hcost : 5 / 16 * (q4 : ℝ) ≤ cost y b - cost y a := by linarith
    set c0 := a - 4 * q4 with hc0
    have hc0a : c0 ≤ a := Nat.sub_le _ _
    have hsplit : cost y b = ∑ i ∈ Finset.range c0, tau (y i) (b - i) +
        ∑ i ∈ Finset.Ico c0 b, tau (y i) (b - i) := by
      unfold cost
      rw [Finset.sum_range_add_sum_Ico _ (by omega : c0 ≤ b)]
    have hlow : ∑ i ∈ Finset.range c0, tau (y i) (a - i) ≤ cost y a := by
      unfold cost
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc0a)
        (fun _ _ _ => tau_nonneg _ _)
    have hdec : 5 / 16 * (q4 : ℝ) ≤ ∑ i ∈ Finset.Ico c0 b, tau (y i) (b - i) +
        ∑ i ∈ Finset.range c0, (tau (y i) (b - i) - tau (y i) (a - i)) := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hM' : ∀ k ∈ M, a + 4 * q4 ≤ k ∧ k < a + 8 * q4 ∧ k ≤ N := by
      intro k hk
      have := hM k hk
      exact ⟨by omega, this.2.1, this.2.2⟩
    by_cases hα : 5 / 32 * (q4 : ℝ) ≤ ∑ i ∈ Finset.Ico c0 b, tau (y i) (b - i)
    · exact weaken 7 le_rfl
        (shell_alpha N y hy a b c0 q4 M hq hc0 (by omega) hbN hM' hα)
    · push Not at hα
      have hβ : 5 / 32 * (q4 : ℝ) ≤
          ∑ i ∈ Finset.range c0, (tau (y i) (b - i) - tau (y i) (a - i)) := by linarith
      have h := shell_beta N y a b c0 q4 M hq hc0 (by omega) (by omega) hbN hM' hβ
      refine le_trans ?_ h
      apply div_le_div_of_nonneg_right _ hSSpos.le
      nlinarith

end LongTails.Proofs.AgingChainShell
