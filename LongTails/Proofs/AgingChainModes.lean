import LongTails.Proofs.AgingChainProfiles

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainModes

open LongTails.Proofs.AgingChainProfiles

open Classical

noncomputable def tau (y : ℝ) (m : ℕ) : ℝ := Dp (clamp y / sc m)

noncomputable def dtau (y : ℝ) (m : ℕ) : ℝ := dDp (clamp y / sc m) * dclamp y / sc m

noncomputable def ddtau (y : ℝ) (m : ℕ) : ℝ :=
  ddDp (clamp y / sc m) * (dclamp y / sc m) ^ 2 + dDp (clamp y / sc m) * ddclamp y / sc m

lemma tau_hasDerivAt (y : ℝ) (m : ℕ) : HasDerivAt (fun x => tau x m) (dtau y m) y := by
  have h : HasDerivAt (Dp ∘ fun x => clamp x / sc m)
      (dDp (clamp y / sc m) * (dclamp y / sc m)) y :=
    (Dp_hasDerivAt (clamp y / sc m)).comp y ((clamp_hasDerivAt y).div_const (sc m))
  have h' : HasDerivAt (fun x => tau x m) (dDp (clamp y / sc m) * (dclamp y / sc m)) y := h
  refine h'.congr_deriv ?_
  simp only [dtau]; ring

lemma dtau_hasDerivAt (y : ℝ) (m : ℕ) : HasDerivAt (fun x => dtau x m) (ddtau y m) y := by
  have h0 : HasDerivAt (dDp ∘ fun x => clamp x / sc m)
      (ddDp (clamp y / sc m) * (dclamp y / sc m)) y :=
    (dDp_hasDerivAt (clamp y / sc m)).comp y ((clamp_hasDerivAt y).div_const (sc m))
  have h1 : HasDerivAt (fun x => dDp (clamp x / sc m))
      (ddDp (clamp y / sc m) * (dclamp y / sc m)) y := h0
  have h2 : HasDerivAt (fun x => dclamp x / sc m) (ddclamp y / sc m) y :=
    (dclamp_hasDerivAt y).div_const (sc m)
  have h := h1.mul h2
  have e : (fun x => dtau x m) = fun x => dDp (clamp x / sc m) * (dclamp x / sc m) := by
    funext x; simp only [dtau]; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [ddtau]; ring

lemma arg_ge (y : ℝ) {m : ℕ} (hm : 1 ≤ m) : -(3 / 128) ≤ clamp y / sc m := by
  have hs := one_le_sc hm
  have hp := sc_pos m
  have hc := clamp_ge y
  rw [le_div_iff₀ hp]
  rcases le_total 0 (clamp y) with h | h
  · nlinarith
  · nlinarith

lemma tau_nonneg (y : ℝ) (m : ℕ) : 0 ≤ tau y m := Dp_nonneg _

lemma tau_le (y : ℝ) {m : ℕ} (hm : 1 ≤ m) : tau y m ≤ 27 / 25 := Dp_le (arg_ge y hm)

lemma dtau_nonpos (y : ℝ) (m : ℕ) : dtau y m ≤ 0 := by
  unfold dtau
  have h1 := dDp_nonpos (clamp y / sc m)
  have h2 := dclamp_nonneg y
  have h3 := sc_pos m
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3.le

lemma dtau_abs_le (y : ℝ) {m : ℕ} (hm : 1 ≤ m) : -dtau y m ≤ 16 / 5 / sc m := by
  unfold dtau
  have h1 := dDp_abs_le (arg_ge y hm)
  have h0 := dDp_nonpos (clamp y / sc m)
  have h2 := dclamp_nonneg y
  have h2' := dclamp_le_one y
  have h3 := sc_pos m
  rw [← neg_div, div_le_div_iff_of_pos_right h3]
  nlinarith

lemma ddtau_abs_le (y : ℝ) {m : ℕ} (hm : 1 ≤ m) : |ddtau y m| ≤ 417 := by
  unfold ddtau
  have h1 := dDp_abs_le (arg_ge y hm)
  have h0 := dDp_nonpos (clamp y / sc m)
  have h4 := ddDp_le (arg_ge y hm)
  have h5 := ddDp_nonneg (clamp y / sc m)
  have h2 := dclamp_nonneg y
  have h2' := dclamp_le_one y
  have h6 := ddclamp_nonneg y
  have h7 := ddclamp_le y
  have h3 := sc_pos m
  have hs := one_le_sc hm
  have hq : 0 ≤ dclamp y / sc m := div_nonneg h2 h3.le
  have hq1 : dclamp y / sc m ≤ 1 := by
    rw [div_le_one h3]; linarith
  have hq2 : (dclamp y / sc m) ^ 2 ≤ 1 := by nlinarith
  have hA : 0 ≤ ddDp (clamp y / sc m) * (dclamp y / sc m) ^ 2 := mul_nonneg h5 (sq_nonneg _)
  have hA' : ddDp (clamp y / sc m) * (dclamp y / sc m) ^ 2 ≤ 13 / 2 := by
    nlinarith [mul_le_mul h4 hq2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 13 / 2)]
  have hB : -(dDp (clamp y / sc m) * ddclamp y / sc m) ≤ 16 / 5 * 128 := by
    rw [← neg_div, div_le_iff₀ h3]
    nlinarith [mul_le_mul h1 h7 h6 (by norm_num : (0 : ℝ) ≤ 16 / 5)]
  have hB' : dDp (clamp y / sc m) * ddclamp y / sc m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 h6) h3.le
  rw [abs_le]
  constructor <;> linarith

noncomputable def cost (y : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, tau (y i) (k - i)

lemma cost_nonneg (y : ℕ → ℝ) (k : ℕ) : 0 ≤ cost y k :=
  Finset.sum_nonneg (fun _ _ => tau_nonneg _ _)

lemma cost_zero (y : ℕ → ℝ) : cost y 0 = 0 := by simp [cost]

lemma tau_age_ge (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    -(3 / 40) * (1 / sc m - 1 / sc (m + 1)) ≤ tau y (m + 1) - tau y m := by
  have hp := sc_pos m
  have hp' := sc_pos (m + 1)
  have hmono := sc_mono (Nat.le_succ m)
  have hd : 0 ≤ 1 / sc m - 1 / sc (m + 1) := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hp hmono
  unfold tau
  rcases le_total 0 (clamp y) with hc | hc
  · have hle : clamp y / sc (m + 1) ≤ clamp y / sc m :=
      div_le_div_of_nonneg_left hc hp hmono
    have := Dp_antitone hle
    nlinarith
  · have ht := Dp_tangent (clamp y / sc m) (clamp y / sc (m + 1))
    have h1 := dDp_abs_le (arg_ge y hm)
    have h0 := dDp_nonpos (clamp y / sc m)
    have hcl := clamp_ge y
    have e : clamp y / sc (m + 1) - clamp y / sc m = -clamp y * (1 / sc m - 1 / sc (m + 1)) := by
      field_simp; ring
    rw [e] at ht
    have h2 : 0 ≤ -clamp y * (1 / sc m - 1 / sc (m + 1)) := mul_nonneg (by linarith) hd
    have h3 : -clamp y * (1 / sc m - 1 / sc (m + 1)) ≤ 3 / 128 * (1 / sc m - 1 / sc (m + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    nlinarith [mul_le_mul h1 h3 h2 (by norm_num : (0 : ℝ) ≤ 16 / 5)]

lemma cost_succ (y : ℕ → ℝ) (k : ℕ) :
    cost y (k + 1) = tau (y k) 1 + ∑ i ∈ Finset.range k, tau (y i) (k + 1 - i) := by
  unfold cost
  rw [Finset.sum_range_succ, add_comm]
  congr 2
  omega

lemma inv_sc_telescope (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / sc (k - i) - 1 / sc (k - i + 1)) = 1 / sc 1 - 1 / sc (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range k, (1 / sc (k + 1 - (i + 1)) - 1 / sc (k + 1 - (i + 1) + 1)) =
        ∑ i ∈ Finset.range k, (1 / sc (k - i) - 1 / sc (k - i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have : k + 1 - (i + 1) = k - i := by omega
      rw [this]
    rw [e, ih]
    simp only [Nat.sub_zero]
    ring

lemma aging_ge (y : ℕ → ℝ) (k : ℕ) :
    -(3 / 40) ≤ ∑ i ∈ Finset.range k, (tau (y i) (k + 1 - i) - tau (y i) (k - i)) := by
  have h1 : ∑ i ∈ Finset.range k, (-(3 / 40) * (1 / sc (k - i) - 1 / sc (k - i + 1))) ≤
      ∑ i ∈ Finset.range k, (tau (y i) (k + 1 - i) - tau (y i) (k - i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e : k + 1 - i = k - i + 1 := by omega
    rw [e]
    exact tau_age_ge (y i) (by omega)
  rw [← Finset.mul_sum, inv_sc_telescope, sc_one] at h1
  have hp := sc_pos (k + 1)
  have : 0 < 1 / sc (k + 1) := by positivity
  linarith

lemma cost_step_ge (y : ℕ → ℝ) (k : ℕ) : tau (y k) 1 - 3 / 40 ≤ cost y (k + 1) - cost y k := by
  rw [cost_succ]
  have h := aging_ge y k
  rw [Finset.sum_sub_distrib] at h
  unfold cost
  linarith

noncomputable def Em (y : ℕ → ℝ) (k : ℕ) : ℝ := Real.exp ((k : ℝ) / 8 - cost y k)

lemma Em_pos (y : ℕ → ℝ) (k : ℕ) : 0 < Em y k := Real.exp_pos _

lemma Em_zero (y : ℕ → ℝ) : Em y 0 = 1 := by simp [Em, cost_zero]

lemma exp_fifth : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h := Real.add_one_le_exp (-(1 / 5 : ℝ))
  have hpos := Real.exp_pos (1 / 5 : ℝ)
  have hmul : Real.exp (1 / 5) * Real.exp (-(1 / 5)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

lemma exp_decay : Real.exp (-(71 / 320)) ≤ 41 / 50 := by
  have h := Real.add_one_le_exp (71 / 320 : ℝ)
  have hpos := Real.exp_pos (-(71 / 320) : ℝ)
  have hmul : Real.exp (71 / 320) * Real.exp (-(71 / 320)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

lemma Em_step (y : ℕ → ℝ) (k : ℕ) : Em y (k + 1) ≤ 5 / 4 * Em y k := by
  have h := cost_step_ge y k
  have ht := tau_nonneg (y k) 1
  have e : ((k + 1 : ℕ) : ℝ) / 8 - cost y (k + 1) ≤ 1 / 5 + ((k : ℝ) / 8 - cost y k) := by
    push_cast; linarith
  unfold Em
  calc Real.exp (((k + 1 : ℕ) : ℝ) / 8 - cost y (k + 1))
      ≤ Real.exp (1 / 5 + ((k : ℝ) / 8 - cost y k)) := Real.exp_le_exp.mpr e
    _ = Real.exp (1 / 5) * Real.exp ((k : ℝ) / 8 - cost y k) := Real.exp_add _ _
    _ ≤ 5 / 4 * Real.exp ((k : ℝ) / 8 - cost y k) :=
        mul_le_mul_of_nonneg_right exp_fifth (Real.exp_pos _).le

lemma tau_low {y : ℝ} (h : y < 1 / 4) : 27 / 64 ≤ tau y 1 := by
  unfold tau
  rw [sc_one, div_one]
  have hc := clamp_lt_of_lt (by norm_num : (0 : ℝ) ≤ 1 / 4) h
  have := Dp_antitone hc.le
  rw [Dp_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at this
  norm_num at this
  linarith

lemma Em_step_low (y : ℕ → ℝ) (k : ℕ) (h : y k < 1 / 4) : Em y (k + 1) ≤ 41 / 50 * Em y k := by
  have hc := cost_step_ge y k
  have ht := tau_low h
  have e : ((k + 1 : ℕ) : ℝ) / 8 - cost y (k + 1) ≤ -(71 / 320) + ((k : ℝ) / 8 - cost y k) := by
    push_cast; linarith
  unfold Em
  calc Real.exp (((k + 1 : ℕ) : ℝ) / 8 - cost y (k + 1))
      ≤ Real.exp (-(71 / 320) + ((k : ℝ) / 8 - cost y k)) := Real.exp_le_exp.mpr e
    _ = Real.exp (-(71 / 320)) * Real.exp ((k : ℝ) / 8 - cost y k) := Real.exp_add _ _
    _ ≤ 41 / 50 * Real.exp ((k : ℝ) / 8 - cost y k) :=
        mul_le_mul_of_nonneg_right exp_decay (Real.exp_pos _).le

def Low (y : ℕ → ℝ) (k : ℕ) : Prop := 2 ≤ k ∧ y (k - 2) < 1 / 4

noncomputable def gq (y : ℕ → ℝ) (k : ℕ) : ℝ := if k < 2 then 1 else gate (y (k - 2))

lemma gq_nonneg (y : ℕ → ℝ) (k : ℕ) : 0 ≤ gq y k := by
  unfold gq; split_ifs
  · norm_num
  · exact gate_nonneg _

lemma gq_le_one (y : ℕ → ℝ) (k : ℕ) : gq y k ≤ 1 := by
  unfold gq; split_ifs
  · norm_num
  · exact gate_le_one _

lemma gq_of_not_low {y : ℕ → ℝ} {k : ℕ} (h : ¬ Low y k) : gq y k = 1 := by
  unfold gq
  split_ifs with hk
  · rfl
  · apply gate_of_ge
    by_contra hc
    exact h ⟨by omega, lt_of_not_ge hc⟩

noncomputable def am (y : ℕ → ℝ) (k : ℕ) : ℝ := gq y k * Em y k

lemma am_nonneg (y : ℕ → ℝ) (k : ℕ) : 0 ≤ am y k := mul_nonneg (gq_nonneg y k) (Em_pos y k).le

noncomputable def Zs (N : ℕ) (y : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (N + 1), am y k

lemma one_le_Zs (N : ℕ) (y : ℕ → ℝ) : 1 ≤ Zs N y := by
  unfold Zs
  have h : am y 0 ≤ ∑ k ∈ Finset.range (N + 1), am y k :=
    Finset.single_le_sum (fun k _ => am_nonneg y k) (Finset.mem_range.mpr (Nat.succ_pos N))
  have e : am y 0 = 1 := by simp [am, gq, Em_zero]
  linarith

lemma Zs_pos (N : ℕ) (y : ℕ → ℝ) : 0 < Zs N y := lt_of_lt_of_le one_pos (one_le_Zs N y)

noncomputable def lowSum (y : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), if Low y k then Em y k else 0

noncomputable def openSum (y : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), if Low y k then 0 else Em y k

lemma gate_invariant (y : ℕ → ℝ) (K : ℕ) :
    (¬ Low y K → 7 * Em y K ≤ 7 * openSum y K - lowSum y K) ∧
    (Low y K → 57 / 10 * Em y (K - 1) ≤ 7 * openSum y K - lowSum y K) := by
  induction K with
  | zero =>
    have h0 : ¬ Low y 0 := fun h => by have := h.1; omega
    refine ⟨fun _ => ?_, fun h => absurd h h0⟩
    simp [openSum, lowSum, h0]
  | succ K ih =>
    have hA : 0 ≤ 7 * openSum y K - lowSum y K := by
      by_cases hl : Low y K
      · have := ih.2 hl
        have := Em_pos y (K - 1)
        linarith
      · have := ih.1 hl
        have := Em_pos y K
        linarith
    have eo : openSum y (K + 1) = openSum y K + if Low y (K + 1) then 0 else Em y (K + 1) := by
      unfold openSum; rw [Finset.sum_range_succ]
    have el : lowSum y (K + 1) = lowSum y K + if Low y (K + 1) then Em y (K + 1) else 0 := by
      unfold lowSum; rw [Finset.sum_range_succ]
    constructor
    · intro hn
      rw [eo, el, ifNeg hn, ifNeg hn]
      linarith
    · intro hl
      rw [eo, el, ifPos hl, ifPos hl]
      simp only [Nat.add_sub_cancel]
      have hs := Em_step y K
      by_cases hK : Low y K
      · have h1 := ih.2 hK
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by have := hK.1; omega⟩
        have hlow : y K' < 1 / 4 := by
          have := hl.2
          simpa using this
        have h2 := Em_step_low y K' hlow
        simp only [Nat.add_sub_cancel] at h1
        have := Em_pos y K'
        linarith
      · have h1 := ih.1 hK
        have := Em_pos y K
        linarith

lemma lowSum_le (y : ℕ → ℝ) (K : ℕ) : lowSum y K ≤ 7 * openSum y K := by
  by_cases hl : Low y K
  · have := (gate_invariant y K).2 hl
    have := Em_pos y (K - 1)
    linarith
  · have := (gate_invariant y K).1 hl
    have := Em_pos y K
    linarith

lemma openSum_le_Zs (N : ℕ) (y : ℕ → ℝ) : openSum y N ≤ Zs N y := by
  unfold openSum Zs
  apply Finset.sum_le_sum
  intro k _
  split_ifs with h
  · exact am_nonneg y k
  · unfold am
    rw [gq_of_not_low h, one_mul]

lemma lowSum_le_Zs (N : ℕ) (y : ℕ → ℝ) : lowSum y N ≤ 7 * Zs N y :=
  (lowSum_le y N).trans (mul_le_mul_of_nonneg_left (openSum_le_Zs N y) (by norm_num))

lemma Em_low_le (N : ℕ) (y : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) (hl : Low y k) :
    Em y k ≤ 7 * Zs N y := by
  refine le_trans ?_ (lowSum_le_Zs N y)
  unfold lowSum
  have h := Finset.single_le_sum (f := fun k => if Low y k then Em y k else 0)
    (fun k _ => by split_ifs <;> first | exact (Em_pos y k).le | exact le_rfl)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  simpa [hl] using h

end LongTails.Proofs.AgingChainModes
