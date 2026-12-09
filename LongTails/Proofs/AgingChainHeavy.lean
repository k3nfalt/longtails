import LongTails.Proofs.AgingChainUpper
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainHeavy

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine LongTails.Proofs.AgingChainUpper

noncomputable def pk (N : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ := am y k / Zs N y

noncomputable def gs (y : ℕ → ℝ) (i k : ℕ) : ℝ := -dtau (y i) (k - i)

noncomputable def Gi (N : ℕ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  8 * ∑ k ∈ Finset.range (N + 1), if i < k then pk N y k * gs y i k else 0

lemma pk_nonneg (N : ℕ) (y : ℕ → ℝ) (k : ℕ) : 0 ≤ pk N y k :=
  div_nonneg (am_nonneg y k) (Zs_pos N y).le

lemma pk_sum (N : ℕ) (y : ℕ → ℝ) : ∑ k ∈ Finset.range (N + 1), pk N y k = 1 := by
  unfold pk
  rw [← Finset.sum_div]
  exact div_self (Zs_pos N y).ne'

lemma gs_nonneg (y : ℕ → ℝ) (i k : ℕ) : 0 ≤ gs y i k := by
  unfold gs; have := dtau_nonpos (y i) (k - i); linarith

lemma Gi_nonneg (N : ℕ) (y : ℕ → ℝ) (i : ℕ) : 0 ≤ Gi N y i := by
  unfold Gi
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact mul_nonneg (pk_nonneg N y k) (gs_nonneg y i k)
  · exact le_rfl

lemma SS_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ SS N := by
  have h := SS_mono hN
  have e : SS 1 = 1 := by simp [SS, sc_one]
  linarith

lemma acc (N : ℕ) (y : ℕ → ℝ) (S M : Finset ℕ) (w : ℕ → ℝ) (hS : S ⊆ Finset.range N)
    (hM : M ⊆ Finset.range (N + 1)) (hw0 : ∀ i ∈ S, 0 ≤ w i)
    (h : ∀ i ∈ S, ∀ k ∈ M, i < k ∧ w i ≤ gs y i k) :
    64 * (∑ k ∈ M, pk N y k) ^ 2 * ∑ i ∈ S, w i ^ 2 ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  have hP : 0 ≤ ∑ k ∈ M, pk N y k := Finset.sum_nonneg (fun k _ => pk_nonneg N y k)
  have h1 : ∀ i ∈ S, 8 * ((∑ k ∈ M, pk N y k) * w i) ≤ Gi N y i := by
    intro i hi
    unfold Gi
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc (∑ k ∈ M, pk N y k) * w i = ∑ k ∈ M, pk N y k * w i := by rw [Finset.sum_mul]
      _ ≤ ∑ k ∈ M, if i < k then pk N y k * gs y i k else 0 := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hik, hwk⟩ := h i hi k hk
          rw [ifPos hik]
          exact mul_le_mul_of_nonneg_left hwk (pk_nonneg N y k)
      _ ≤ ∑ k ∈ Finset.range (N + 1), if i < k then pk N y k * gs y i k else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hM
          intro k _ _
          split_ifs
          · exact mul_nonneg (pk_nonneg N y k) (gs_nonneg y i k)
          · exact le_rfl
  calc 64 * (∑ k ∈ M, pk N y k) ^ 2 * ∑ i ∈ S, w i ^ 2
      = ∑ i ∈ S, (8 * ((∑ k ∈ M, pk N y k) * w i)) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ ∑ i ∈ S, Gi N y i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_left₀ (by have := hw0 i hi; positivity) (h1 i hi) 2
    _ ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)

lemma sc_ratio (m : ℕ) : (sc (m + 1) - sc m) / sc m ≤ 1 / (128 * sc m ^ 2) := by
  have hp := sc_pos m
  have h := sc_succ_sub m
  rw [div_le_div_iff₀ hp (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

lemma tau_age_le {y : ℝ} (hy : -(1 / 64) ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    tau y (m + 1) - tau y m ≤ -dtau y m / (128 * sc m) + 3 / (4 * (63 + (m : ℝ)) ^ 2) := by
  have hp := sc_pos m
  have hp' := sc_pos (m + 1)
  have hmono := sc_mono (Nat.le_succ m)
  have hsq := sc_sq m
  have hdt := dtau_nonpos y m
  have hr : 0 ≤ -dtau y m / (128 * sc m) := div_nonneg (by linarith) (by positivity)
  have hq : (0 : ℝ) ≤ 3 / (4 * (63 + (m : ℝ)) ^ 2) := by positivity
  unfold tau
  rw [clamp_of_ge hy]
  rcases lt_or_ge y 0 with hneg | hpos
  · have hle : y / sc m ≤ y / sc (m + 1) := by
      rw [div_le_div_iff₀ hp hp']
      nlinarith
    have := Dp_antitone hle
    linarith
  · set a := y / sc m with ha
    set b := y / sc (m + 1) with hb
    have hb0 : 0 ≤ b := div_nonneg hpos hp'.le
    have hba : b ≤ a := div_le_div_of_nonneg_left hpos hp hmono
    rcases le_or_gt 1 b with hb1 | hb1
    · rw [Dp_of_ge hb1, Dp_of_ge (hb1.trans hba)]
      linarith
    · have hq2 := Dp_quadratic hb0 hba
      have hd : a - b ≤ 1 / (128 * sc m ^ 2) := by
        have e : a - b = b * ((sc (m + 1) - sc m) / sc m) := by
          rw [ha, hb]; field_simp
        rw [e]
        have h1 := sc_ratio m
        have h0 : 0 ≤ (sc (m + 1) - sc m) / sc m := div_nonneg (by linarith) hp.le
        calc b * ((sc (m + 1) - sc m) / sc m) ≤ 1 * ((sc (m + 1) - sc m) / sc m) :=
              mul_le_mul_of_nonneg_right hb1.le h0
          _ ≤ 1 / (128 * sc m ^ 2) := by rw [one_mul]; exact h1
      have hd0 : 0 ≤ a - b := by linarith
      have e1 : (1 : ℝ) / (128 * sc m ^ 2) = 1 / (2 * (63 + (m : ℝ))) := by
        rw [hsq]; field_simp; ring
      have hdDp := dDp_nonpos a
      have hfirst : -dDp a * (a - b) ≤ -dtau y m / (128 * sc m) := by
        have e2 : -dtau y m / (128 * sc m) = -dDp a * (1 / (128 * sc m ^ 2)) := by
          unfold dtau
          rw [clamp_of_ge hy, dclamp_of_ge hy, ← ha]
          field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_left hd (by linarith)
      have hsecond : 3 * (b - a) ^ 2 ≤ 3 / (4 * (63 + (m : ℝ)) ^ 2) := by
        rw [e1] at hd
        have h2 : (b - a) ^ 2 ≤ (1 / (2 * (63 + (m : ℝ)))) ^ 2 := by
          have : (b - a) ^ 2 = (a - b) ^ 2 := by ring
          rw [this]
          exact pow_le_pow_left₀ hd0 hd 2
        have e3 : (1 / (2 * (63 + (m : ℝ)))) ^ 2 = 1 / (4 * (63 + (m : ℝ)) ^ 2) := by
          field_simp; ring
        rw [e3] at h2
        have e4 : (3 : ℝ) / (4 * (63 + (m : ℝ)) ^ 2) = 3 * (1 / (4 * (63 + (m : ℝ)) ^ 2)) := by
          ring
        rw [e4]
        linarith
      nlinarith

lemma inv_sq_tele (k : ℕ) :
    ∑ i ∈ Finset.range k, 1 / (63 + ((k - i : ℕ) : ℝ)) ^ 2 ≤ 1 / 63 := by
  have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, 1 / (63 + ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 / 63 - 1 / (63 + (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have e : 1 / (63 + ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (63 + (k : ℝ)) - 1 / (63 + ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have e : ∑ i ∈ Finset.range k, 1 / (63 + ((k - i : ℕ) : ℝ)) ^ 2 =
      ∑ j ∈ Finset.range k, 1 / (63 + ((j + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun j => 1 / (63 + ((j + 1 : ℕ) : ℝ)) ^ 2) k]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    have e : k - 1 - i + 1 = k - i := by omega
    rw [e]
  rw [e]
  have := h k
  have hk : (0 : ℝ) < 1 / (63 + (k : ℝ)) := by positivity
  linarith

lemma aging_le (y : ℕ → ℝ) (k : ℕ) (hy : ∀ i < k, -(1 / 64) ≤ y i) :
    ∑ i ∈ Finset.range k, (tau (y i) (k + 1 - i) - tau (y i) (k - i)) ≤
      ∑ i ∈ Finset.range k, gs y i k / (128 * sc (k - i)) + 1 / 84 := by
  have h1 : ∑ i ∈ Finset.range k, (tau (y i) (k + 1 - i) - tau (y i) (k - i)) ≤
      ∑ i ∈ Finset.range k, (gs y i k / (128 * sc (k - i)) +
        3 / 4 * (1 / (63 + ((k - i : ℕ) : ℝ)) ^ 2)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e : k + 1 - i = k - i + 1 := by omega
    rw [e]
    have := tau_age_le (hy i hi') (m := k - i) (by omega)
    unfold gs
    have e2 : (3 : ℝ) / (4 * (63 + ((k - i : ℕ) : ℝ)) ^ 2) =
        3 / 4 * (1 / (63 + ((k - i : ℕ) : ℝ)) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := inv_sq_tele k
  linarith

lemma gs_age_one {y : ℕ → ℝ} {i : ℕ} (hy : -(1 / 64) ≤ y i) (h1 : y i ≤ 1) :
    gs y i (i + 1) = 3 * (1 - y i) ^ 2 := by
  unfold gs dtau
  rw [Nat.add_sub_cancel_left, sc_one, clamp_of_ge hy, dclamp_of_ge hy, div_one, div_one,
    dDp_of_le h1]
  ring

lemma tau_one {y : ℝ} (hy : -(1 / 64) ≤ y) : tau y 1 = Dp y := by
  unfold tau; rw [sc_one, clamp_of_ge hy, div_one]

lemma exp_lower : (1 : ℝ) / 3 ≤ Real.exp (1 / 16 - 27 / 25) := by
  have h1 : Real.exp (27 / 25 - 1 / 16) ≤ 3 := by
    have e : (27 / 25 - 1 / 16 : ℝ) = 1 + 7 / 400 := by norm_num
    rw [e, Real.exp_add]
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h := Real.add_one_le_exp (-(7 / 400 : ℝ))
    have hpos := Real.exp_pos (7 / 400 : ℝ)
    have hpos1 := Real.exp_pos (1 : ℝ)
    have hmul : Real.exp (7 / 400) * Real.exp (-(7 / 400)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : Real.exp (7 / 400) ≤ 400 / 393 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    nlinarith
  have e : (1 / 16 - 27 / 25 : ℝ) = -(27 / 25 - 1 / 16) := by ring
  rw [e, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) h1

lemma heavy_first (N : ℕ) (y : ℕ → ℝ) (hy : ∀ i < N, -(1 / 64) ≤ y i) {k : ℕ} (hkN : k ≤ N)
    (hk1 : 1 ≤ k) (hlow : y (k - 1) < 1 / 4) (π : ℝ) (hπ : 0 ≤ π) (hp : π ≤ pk N y k) :
    π ^ 2 ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  have hi : k - 1 < N := by omega
  have h := acc N y {k - 1} {k} (fun _ => 27 / 16)
    (by simpa using hi) (by simp; omega) (fun _ _ => by norm_num)
    (by
      intro i hi' k' hk'
      rw [Finset.mem_singleton] at hi' hk'
      rw [hi', hk']
      refine ⟨by omega, ?_⟩
      have hg := gs_age_one (i := k - 1) (hy _ hi) (by linarith : y (k - 1) ≤ 1)
      have e : k - 1 + 1 = k := by omega
      rw [e] at hg
      rw [hg]
      nlinarith)
  simp only [Finset.sum_singleton] at h
  have hp2 : π ^ 2 ≤ pk N y k ^ 2 := pow_le_pow_left₀ hπ hp 2
  nlinarith [sq_nonneg (pk N y k)]

theorem heavy (N : ℕ) (y : ℕ → ℝ) (hy : ∀ i < N, -(1 / 64) ≤ y i) (hN : 1 ≤ N)
    (hu : y (N - 1) < 1 / 4) :
    ∀ (r k : ℕ), k + r = N → ∀ π : ℝ, 0 ≤ π → π ≤ pk N y k →
      π ^ 2 / SS N ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
  have hSS := SS_ge_one hN
  have hSSpos : 0 < SS N := lt_of_lt_of_le one_pos hSS
  have key : ∀ π : ℝ, π ^ 2 ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 →
      π ^ 2 / SS N ≤ ∑ i ∈ Finset.range N, Gi N y i ^ 2 := by
    intro π h
    refine le_trans ?_ h
    rw [div_le_iff₀ hSSpos]
    nlinarith [sq_nonneg π]
  intro r
  induction r with
  | zero =>
    intro k hk π hπ hp
    have hkN : k = N := by omega
    apply key
    exact heavy_first N y hy (by omega) (by omega) (by rw [hkN]; exact hu) π hπ hp
  | succ r ih =>
    intro k hk π hπ hp
    by_cases hc : 1 ≤ k ∧ y (k - 1) < 1 / 4
    · apply key
      exact heavy_first N y hy (by omega) hc.1 hc.2 π hπ hp
    · have hkN : k < N := by omega
      have hnl : ¬ Low y (k + 1) := by
        intro hl
        apply hc
        refine ⟨by have := hl.1; omega, ?_⟩
        have := hl.2
        simpa using this
      have hgq : gq y (k + 1) = 1 := gq_of_not_low hnl
      have hZ := Zs_pos N y
      have hcs := cost_succ y k
      set A := ∑ i ∈ Finset.range k, (tau (y i) (k + 1 - i) - tau (y i) (k - i)) with hA
      have hδ : cost y (k + 1) - cost y k = tau (y k) 1 + A := by
        rw [hcs, hA, Finset.sum_sub_distrib]
        unfold cost
        ring
      have hEm : Em y (k + 1) = Em y k * Real.exp (1 / 8 - (cost y (k + 1) - cost y k)) := by
        unfold Em
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hpk1 : pk N y (k + 1) = Em y (k + 1) / Zs N y := by
        unfold pk am; rw [hgq, one_mul]
      have hpk0 : pk N y k ≤ Em y k / Zs N y := by
        unfold pk am
        apply div_le_div_of_nonneg_right _ hZ.le
        have := gq_le_one y k
        have := (Em_pos y k).le
        nlinarith
      have hEpos := Em_pos y k
      by_cases hd : cost y (k + 1) - cost y k ≤ 1 / 8
      · apply ih (k + 1) (by omega) π hπ
        rw [hpk1]
        refine hp.trans (hpk0.trans ?_)
        apply div_le_div_of_nonneg_right _ hZ.le
        rw [hEm]
        have : 1 ≤ Real.exp (1 / 8 - (cost y (k + 1) - cost y k)) :=
          Real.one_le_exp (by linarith)
        nlinarith
      · push Not at hd
        have hpkk : π ≤ Em y k / Zs N y := hp.trans hpk0
        by_cases hAge : 1 / 16 ≤ A
        · have hag := aging_le y k (fun i hi => hy i (by omega))
          rw [← hA] at hag
          have hsum : 17 / 336 ≤ ∑ i ∈ Finset.range k, gs y i k / (128 * sc (k - i)) := by
            linarith
          have hcs2 : (∑ i ∈ Finset.range k, gs y i k * (1 / (128 * sc (k - i)))) ^ 2 ≤
              (∑ i ∈ Finset.range k, gs y i k ^ 2) *
                ∑ i ∈ Finset.range k, (1 / (128 * sc (k - i))) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          have e1 : ∑ i ∈ Finset.range k, gs y i k * (1 / (128 * sc (k - i))) =
              ∑ i ∈ Finset.range k, gs y i k / (128 * sc (k - i)) := by
            apply Finset.sum_congr rfl; intro i _; ring
          have e2 : ∑ i ∈ Finset.range k, (1 / (128 * sc (k - i))) ^ 2 = SS k / 16384 := by
            rw [← inv_sq_reflect, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i _
            have := sc_pos (k - i)
            field_simp
            norm_num
          rw [e1, e2] at hcs2
          have hSk : SS k ≤ SS N := SS_mono hkN.le
          have hg2 : 0 ≤ ∑ i ∈ Finset.range k, gs y i k ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have h17 : (17 / 336 : ℝ) ^ 2 ≤
              (∑ i ∈ Finset.range k, gs y i k / (128 * sc (k - i))) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hsum 2
          have h3 : (17 / 336 : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range k, gs y i k ^ 2) * (SS N / 16384) :=
            h17.trans (hcs2.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hSk (by norm_num)) hg2))
          have hacc := acc N y (Finset.range k) {k} (fun i => gs y i k)
            (Finset.range_mono hkN.le) (by simp; omega) (fun i _ => gs_nonneg y i k)
            (by
              intro i hi k' hk'
              rw [Finset.mem_singleton] at hk'
              rw [hk']
              exact ⟨Finset.mem_range.mp hi, le_rfl⟩)
          simp only [Finset.sum_singleton] at hacc
          have hp2 : π ^ 2 ≤ pk N y k ^ 2 := pow_le_pow_left₀ hπ hp 2
          rw [div_le_iff₀ hSSpos]
          have h4 : 1 ≤ 64 * ((∑ i ∈ Finset.range k, gs y i k ^ 2) * SS N) := by
            nlinarith
          have h5 : 0 ≤ (∑ i ∈ Finset.range k, gs y i k ^ 2) * SS N := mul_nonneg hg2 hSSpos.le
          calc π ^ 2 ≤ π ^ 2 * (64 * ((∑ i ∈ Finset.range k, gs y i k ^ 2) * SS N)) := by
                nlinarith [sq_nonneg π]
            _ ≤ pk N y k ^ 2 * (64 * ((∑ i ∈ Finset.range k, gs y i k ^ 2) * SS N)) :=
                mul_le_mul_of_nonneg_right hp2 (by positivity)
            _ = (64 * pk N y k ^ 2 * ∑ i ∈ Finset.range k, gs y i k ^ 2) * SS N := by ring
            _ ≤ (∑ i ∈ Finset.range N, Gi N y i ^ 2) * SS N :=
                mul_le_mul_of_nonneg_right hacc hSSpos.le
        · push Not at hAge
          apply key
          have hyk := hy k hkN
          have hτ : 1 / 16 < tau (y k) 1 := by linarith
          have hτle := tau_le (y k) (m := 1) le_rfl
          rw [tau_one hyk] at hτ hτle
          have hy1 : y k < 1 := by
            by_contra hc1
            push Not at hc1
            rw [Dp_of_ge hc1] at hτ
            norm_num at hτ
          rw [Dp_of_le hy1.le] at hτ
          have hp39 : 39 / 100 ≤ 1 - y k := by
            by_contra hc2
            push Not at hc2
            have h0 : 0 ≤ 1 - y k := by linarith
            have : (1 - y k) ^ 3 ≤ (39 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ h0 hc2.le 3
            norm_num at this
            linarith
          have hexp : (1 : ℝ) / 3 ≤ Real.exp (1 / 8 - (cost y (k + 1) - cost y k)) := by
            refine exp_lower.trans (Real.exp_le_exp.mpr ?_)
            rw [hδ, tau_one hyk]
            linarith
          have hpk1' : π / 3 ≤ pk N y (k + 1) := by
            rw [hpk1, hEm]
            have h6 : π * (1 / 3) ≤ Em y k / Zs N y *
                Real.exp (1 / 8 - (cost y (k + 1) - cost y k)) :=
              mul_le_mul hpkk hexp (by norm_num) (div_nonneg hEpos.le hZ.le)
            have e : Em y k * Real.exp (1 / 8 - (cost y (k + 1) - cost y k)) / Zs N y =
                Em y k / Zs N y * Real.exp (1 / 8 - (cost y (k + 1) - cost y k)) := by ring
            rw [e]
            linarith
          have hacc := acc N y {k} {k + 1} (fun _ => 3 * (1 - y k) ^ 2)
            (by simpa using hkN) (by simp; omega) (fun _ _ => by positivity)
            (by
              intro i hi k' hk'
              rw [Finset.mem_singleton] at hi hk'
              rw [hi, hk']
              exact ⟨Nat.lt_succ_self _, (gs_age_one hyk hy1.le).ge⟩)
          simp only [Finset.sum_singleton] at hacc
          have hp3 : (π / 3) ^ 2 ≤ pk N y (k + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpk1' 2
          have hq : (39 / 100 : ℝ) ^ 4 ≤ (1 - y k) ^ 4 := pow_le_pow_left₀ (by norm_num) hp39 4
          have h7 : 64 * (π / 3) ^ 2 * (3 * (1 - y k) ^ 2) ^ 2 ≤
              64 * pk N y (k + 1) ^ 2 * (3 * (1 - y k) ^ 2) ^ 2 := by
            have : 0 ≤ (3 * (1 - y k) ^ 2) ^ 2 := sq_nonneg _
            nlinarith
          have h8 : π ^ 2 ≤ 64 * (π / 3) ^ 2 * (3 * (1 - y k) ^ 2) ^ 2 := by
            have e : 64 * (π / 3) ^ 2 * (3 * (1 - y k) ^ 2) ^ 2 = 64 * π ^ 2 * (1 - y k) ^ 4 := by
              ring
            rw [e]
            norm_num at hq
            nlinarith [sq_nonneg π]
          linarith

end LongTails.Proofs.AgingChainHeavy
