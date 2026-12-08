import LongTails.Proofs.SeparatorConstantStepOscillation

namespace LongTails.Proofs.SeparatorConstantStepScores

open LongTails.Proofs.SeparatorConstantStepWeight LongTails.Proofs.SeparatorConstantStepOscillation
  Finset

structure Rec (g σ m mE mC : ℝ) (sA sB sE sC : ℕ → ℝ) : Prop where
  A0 : sA 0 = 0
  B0 : sB 0 = 0
  E0 : sE 0 = 0
  C0 : sC 0 = 0
  A : ∀ t, sA (t + 1) = sA t + σ * m * lw (sA t) * (1 + 2 * g ^ 2) +
    σ * m * lw (sB t) * (2 * g ^ 2 - 1) + σ * mE * lw (sE t) * (g ^ 2 - 1 / 4 + 4 * g / 5) -
    σ * mC * lw (sC t) * g ^ 2
  B : ∀ t, sB (t + 1) = sB t + σ * m * lw (sA t) * (2 * g ^ 2 - 1) +
    σ * m * lw (sB t) * (1 + 2 * g ^ 2) + σ * mE * lw (sE t) * (g ^ 2 + 1 / 4 + 4 * g / 5) -
    σ * mC * lw (sC t) * g ^ 2
  E : ∀ t, sE (t + 1) = sE t + σ * m * lw (sA t) * (g ^ 2 - 1 / 4 + 4 * g / 5) +
    σ * m * lw (sB t) * (g ^ 2 + 1 / 4 + 4 * g / 5) + σ * mE * lw (sE t) * (g ^ 2 + 281 / 400) +
    σ * mC * lw (sC t) * (g ^ 2 - 8 * g / 5)
  C : ∀ t, sC (t + 1) = sC t - σ * m * lw (sA t) * g ^ 2 - σ * m * lw (sB t) * g ^ 2 +
    σ * mE * lw (sE t) * (g ^ 2 - 8 * g / 5) + σ * mC * lw (sC t) * (5 * g ^ 2)

noncomputable def eps (t : ℕ) : ℝ := if Even t then -1 else 1

lemma eps_even {t : ℕ} (h : Even t) : eps t = -1 := by simp [eps, h]

lemma eps_odd {t : ℕ} (h : ¬ Even t) : eps t = 1 := by simp [eps, h]

variable {g σ m mE mC : ℝ} {sA sB sE sC : ℕ → ℝ}

section osc

variable (sA sB sE sC) in
noncomputable def P (t : ℕ) : ℝ := (sA t + sB t) / 2

variable (sA sB) in
noncomputable def Y (t : ℕ) : ℝ := (sA t - sB t) / 2

variable (sA sB) in
noncomputable def U (t : ℕ) : ℝ := -((sA t + sB t) / 2) - eps t * ((sA t - sB t) / 2)

variable (sA sB sE) in
noncomputable def W (t : ℕ) : ℝ := sE t + (sA t - sB t) / 2 / 4

lemma lw_pair (t : ℕ) : lw (-U sA sB t) + lw (2 * ((sA t + sB t) / 2) + U sA sB t) =
    lw (sA t) + lw (sB t) := by
  unfold U
  by_cases h : Even t
  · rw [eps_even h]
    rw [show -(-((sA t + sB t) / 2) - -1 * ((sA t - sB t) / 2)) = sB t by ring,
      show 2 * ((sA t + sB t) / 2) + (-((sA t + sB t) / 2) - -1 * ((sA t - sB t) / 2)) = sA t by
        ring]
    ring
  · rw [eps_odd h]
    rw [show -(-((sA t + sB t) / 2) - 1 * ((sA t - sB t) / 2)) = sA t by ring,
      show 2 * ((sA t + sB t) / 2) + (-((sA t + sB t) / 2) - 1 * ((sA t - sB t) / 2)) = sB t by
        ring]

theorem hyp (h : Rec g σ m mE mC sA sB sE sC) (hg : 0 < g) (hg2 : 1000 * g ^ 2 ≤ 1)
    (hm : 0 < m) (ha : 64 ≤ σ * m) (hE1 : 2 * m ≤ mE) (hE2 : mE ≤ 11 / 5 * m) (hC0 : 0 ≤ mC)
    (hC1 : mC ≤ m / 15) :
    Hyp g (σ * m) (mE / m) (mC / m) (U sA sB) (fun t => (sA t + sB t) / 2) (W sA sB sE)
      (fun t => σ * mE * lw (sE t)) (fun t => σ * mC * lw (sC t)) eps := by
  have hσ : 0 < σ := by
    by_contra hc; push Not at hc; nlinarith
  have hmne : m ≠ 0 := hm.ne'
  have hrw1 : ∀ t, σ * m * (mE / m) * lw (W sA sB sE t + eps t * (U sA sB t +
      (sA t + sB t) / 2) / 4) = σ * mE * lw (sE t) := by
    intro t
    have : W sA sB sE t + eps t * (U sA sB t + (sA t + sB t) / 2) / 4 = sE t := by
      unfold W U
      by_cases he : Even t
      · rw [eps_even he]; ring
      · rw [eps_odd he]; ring
    rw [this]; field_simp
  have hg1 : g ≤ 317 / 10000 := by nlinarith
  set a := σ * m with ha_def
  have haE1 : 2 * a ≤ σ * mE := by rw [ha_def]; nlinarith
  have haE2 : σ * mE ≤ 11 / 5 * a := by rw [ha_def]; nlinarith
  have haC0 : 0 ≤ σ * mC := by positivity
  have haC1 : σ * mC ≤ a / 15 := by rw [ha_def]; nlinarith
  set aE := σ * mE with haE_def
  set aC := σ * mC with haC_def
  have hP1 : (sA 1 + sB 1) / 2 = 2 * g ^ 2 * a + aE / 2 * (g ^ 2 + 4 * g / 5) - aC * g ^ 2 / 2 := by
    simp only [h.A 0, h.B 0, h.A0, h.B0, h.E0, h.C0, lw_zero]; ring
  have hU1 : U sA sB 1 = aE / 8 - (2 * g ^ 2 * a + aE / 2 * (g ^ 2 + 4 * g / 5) - aC * g ^ 2 / 2) := by
    unfold U
    rw [eps_odd (by decide)]
    simp only [h.A 0, h.B 0, h.A0, h.B0, h.E0, h.C0, lw_zero]; ring
  have hW1 : W sA sB sE 1 = a * (g ^ 2 + 4 * g / 5) + aE / 2 * (g ^ 2 + 16 / 25) +
      aC / 2 * (g ^ 2 - 8 * g / 5) := by
    unfold W
    simp only [h.A 0, h.B 0, h.E 0, h.A0, h.B0, h.E0, h.C0, lw_zero]; ring
  have hgc : g ^ 2 + 4 * g / 5 ≤ 264 / 10000 := by nlinarith
  have hgc0 : 0 ≤ g ^ 2 + 4 * g / 5 := by positivity
  have hpos1 : 0 ≤ aE / 2 * (g ^ 2 + 4 * g / 5) := by
    apply mul_nonneg (by linarith) hgc0
  have hle1 : aE / 2 * (g ^ 2 + 4 * g / 5) ≤ 11 / 10 * a * (264 / 10000) := by
    apply mul_le_mul (by linarith) hgc hgc0 (by linarith)
  have hgg : 0 ≤ g ^ 2 * (2 * a - aC / 2) := mul_nonneg (sq_nonneg g) (by linarith)
  have hga : g ^ 2 * a ≤ a / 1000 := by nlinarith
  have hgC : 0 ≤ aC * g ^ 2 := by positivity
  refine ⟨hg, hg2, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hm]; linarith
  · rw [div_le_iff₀ hm]; linarith
  · positivity
  · rw [div_le_iff₀ hm]; linarith
  · intro t; unfold eps; split_ifs <;> simp
  · intro t; rw [hrw1]
  · intro t; have := lw_nonneg (sC t); positivity
  · intro t
    have h1 := lw_le_one (sC t)
    have : a * (mC / m) = aC := by rw [ha_def, haC_def]; field_simp
    rw [this]
    nlinarith
  · intro t
    unfold U
    by_cases he : Even t
    · have he1 : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 (Even.add_one he)
      rw [eps_odd he1, eps_even he]
      rw [show -(-((sA t + sB t) / 2) - -1 * ((sA t - sB t) / 2)) = sB t by ring,
        show 2 * ((sA t + sB t) / 2) + (-((sA t + sB t) / 2) - -1 * ((sA t - sB t) / 2)) = sA t by
          ring, h.A t, h.B t]
      ring
    · have he1 : Even (t + 1) := Nat.even_add_one.2 he
      rw [eps_even he1, eps_odd he]
      rw [show -(-((sA t + sB t) / 2) - 1 * ((sA t - sB t) / 2)) = sA t by ring,
        show 2 * ((sA t + sB t) / 2) + (-((sA t + sB t) / 2) - 1 * ((sA t - sB t) / 2)) = sB t by
          ring, h.A t, h.B t]
      ring
  · intro t
    rw [lw_pair, h.A t, h.B t]
    ring
  · intro t
    rw [lw_pair]
    unfold W
    rw [h.A t, h.B t, h.E t]
    ring
  · rw [hP1]; linarith
  · rw [hP1]; linarith
  · rw [hU1]; linarith
  · rw [hU1]; linarith
  · rw [hW1]
    have e1 : 0 ≤ a * (g ^ 2 + 4 * g / 5) := mul_nonneg (by linarith) hgc0
    have e2 : 2 * a * (16 / 25) / 2 ≤ aE / 2 * (g ^ 2 + 16 / 25) := by nlinarith [sq_nonneg g]
    have e3 : -(a / 15 / 2 * (8 * g / 5)) ≤ aC / 2 * (g ^ 2 - 8 * g / 5) := by nlinarith
    nlinarith

end osc

section cargument

lemma sC_le (h : Rec g σ m mE mC sA sB sE sC) (hg : 0 < g) (hg1 : g ≤ 1) (hσ : 0 < σ)
    (hmE : 0 ≤ mE) (hmC : 0 ≤ mC) (t : ℕ) :
    sC t ≤ g ^ 2 * σ * (5 * mC * t - m * ∑ τ ∈ range t, (lw (sA τ) + lw (sB τ))) := by
  induction t with
  | zero => simp [h.C0]
  | succ t ih =>
      rw [h.C t, sum_range_succ]
      have h1 := lw_le_one (sC t)
      have h2 := lw_nonneg (sE t)
      have e1 : σ * mE * lw (sE t) * (g ^ 2 - 8 * g / 5) ≤ 0 := by
        have : 0 ≤ σ * mE * lw (sE t) := by positivity
        have : g ^ 2 - 8 * g / 5 ≤ 0 := by nlinarith
        nlinarith
      have e2 : σ * mC * lw (sC t) * (5 * g ^ 2) ≤ σ * mC * (5 * g ^ 2) := by
        have : 0 ≤ σ * mC * (5 * g ^ 2) := by positivity
        nlinarith
      push_cast
      nlinarith

theorem not_separated (h : Rec g σ m mE mC sA sB sE sC) (hg : 0 < g) (hg2 : 1000 * g ^ 2 ≤ 1)
    (hm : 0 < m) (ha : 64 ≤ σ * m) (hE1 : 2 * m ≤ mE) (hE2 : mE ≤ 11 / 5 * m) (hC0 : 0 ≤ mC)
    (hC1 : mC ≤ m / 15) (t : ℕ)
    (ht : 5 * mC * t ≤ 22 / 25 * m * ((⌊1 / (256 * g ^ 2)⌋₊ : ℕ) + 1 : ℝ)) :
    sA t ≤ 0 ∨ sB t ≤ 0 ∨ sC t ≤ 0 := by
  have hH := hyp h hg hg2 hm ha hE1 hE2 hC0 hC1
  have hσ : 0 < σ := by
    by_contra hc; push Not at hc; nlinarith
  set N := ⌊1 / (256 * g ^ 2)⌋₊ with hN
  have hNg : (N : ℝ) * (256 * g ^ 2) ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / (256 * g ^ 2) by positivity)
    rw [← hN] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hmis := misclassified hH N hNg
  have hpair : ∀ τ, 1 ≤ τ → τ ≤ N → 22 / 25 ≤ lw (sA τ) + lw (sB τ) := by
    intro τ h1 h2
    have hu := hmis τ h1 h2
    have hp := lw_pair (sA := sA) (sB := sB) τ
    have hl : lw (-U sA sB τ) = 1 - lw (U sA sB τ) := lw_neg _
    have hl2 : lw (U sA sB τ) ≤ 3 / 25 := (lw_anti hu).trans lw_two
    have := lw_nonneg (2 * ((sA τ + sB τ) / 2) + U sA sB τ)
    linarith
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · left; rw [h.A0]
  rcases le_or_gt t N with htN | htN
  · have hu := hmis t htpos htN
    unfold U at hu
    by_cases he : Even t
    · rw [eps_even he] at hu; right; left; linarith
    · rw [eps_odd he] at hu; left; linarith
  · right; right
    have hsc := sC_le h hg (by nlinarith) hσ (by linarith) hC0 t
    have hS : 22 / 25 * ((N : ℝ) + 1) ≤ ∑ τ ∈ range t, (lw (sA τ) + lw (sB τ)) := by
      have hsub : range (N + 1) ⊆ range t := range_subset_range.2 (by omega)
      have h1 := sum_le_sum_of_subset_of_nonneg hsub
        (f := fun τ => lw (sA τ) + lw (sB τ))
        (fun τ _ _ => add_nonneg (lw_nonneg _) (lw_nonneg _))
      have h2 : ∑ τ ∈ range (N + 1), (22 / 25 : ℝ) ≤
          ∑ τ ∈ range (N + 1), (lw (sA τ) + lw (sB τ)) := by
        apply sum_le_sum
        intro τ hτ
        rw [mem_range] at hτ
        rcases Nat.eq_zero_or_pos τ with rfl | hτ0
        · rw [h.A0, h.B0, lw_zero]; norm_num
        · exact hpair τ hτ0 (by omega)
      rw [sum_const, card_range, nsmul_eq_mul] at h2
      push_cast at h2
      linarith
    have : 5 * mC * t - m * ∑ τ ∈ range t, (lw (sA τ) + lw (sB τ)) ≤ 0 := by nlinarith
    have : 0 ≤ g ^ 2 * σ := by positivity
    nlinarith

end cargument

section flow

lemma flow_sym (h : Rec g σ m 0 mC sA sB sE sC) (t : ℕ) : sA t = sB t := by
  induction t with
  | zero => rw [h.A0, h.B0]
  | succ t ih => rw [h.A t, h.B t, ih]; ring

lemma flow_step (h : Rec g σ m 0 mC sA sB sE sC) (hσ : 0 < σ) (hmC : 0 ≤ mC) (t : ℕ) :
    sA (t + 1) ≤ sA t + 2 * g ^ 2 * σ * (2 * m * lw (sA t)) := by
  have h1 := h.A t
  rw [← flow_sym h t] at h1
  have := lw_nonneg (sC t)
  have : 0 ≤ σ * mC * lw (sC t) * g ^ 2 := by positivity
  rw [h1]
  nlinarith

theorem flow_not_separated (h : Rec g σ m 0 mC sA sB sE sC) (hσ : 0 < σ) (hg : 0 < g)
    (hm : 0 < m) (hmC : 0 ≤ mC) (h10 : 10 * mC ≤ m) (t : ℕ)
    (ht : 20 * g ^ 2 * σ * mC * t ≤ 1) : sC t ≤ 0 := by
  set lam := 2 * g ^ 2 * σ with hlam
  have hl0 : 0 < lam := by positivity
  set M : ℕ → ℝ := fun t => ∑ τ ∈ range t, 2 * m * lw (sA τ) with hM
  have hM0 : ∀ t, 0 ≤ M t := fun t => sum_nonneg fun τ _ => by have := lw_nonneg (sA τ); positivity
  have hsA : ∀ t, sA t ≤ lam * M t := by
    intro t
    induction t with
    | zero => simp [hM, h.A0]
    | succ t ih =>
        have := flow_step h hσ hmC t
        simp only [hM, sum_range_succ] at ih ⊢
        nlinarith
  have hexp : ∀ t, 1 + lam * m * t ≤ Real.exp (lam * M t) := by
    intro t
    induction t with
    | zero => simp [hM]
    | succ t ih =>
        have hMs : M (t + 1) = M t + 2 * m * lw (sA t) := by simp only [hM, sum_range_succ]
        have hlw : Real.exp (-(lam * M t)) / 2 ≤ lw (sA t) :=
          (lw_ge_exp (by have := hM0 t; positivity)).trans (lw_anti (hsA t))
        have hstep : lam * m * Real.exp (-(lam * M t)) ≤ lam * (M (t + 1) - M t) := by
          rw [hMs]
          have : 0 ≤ lam * m := by positivity
          nlinarith
        have e1 := Real.add_one_le_exp (lam * m * Real.exp (-(lam * M t)))
        have e2 : Real.exp (lam * M (t + 1)) ≥
            Real.exp (lam * M t) * Real.exp (lam * m * Real.exp (-(lam * M t))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have e3 : Real.exp (lam * M t) * Real.exp (-(lam * M t)) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (lam * M t)
        have e4 : Real.exp (lam * M t) * (lam * m * Real.exp (-(lam * M t)) + 1) =
            lam * m + Real.exp (lam * M t) := by linear_combination (lam * m) * e3
        have e5 := mul_le_mul_of_nonneg_left e1 hpos.le
        push_cast
        linarith
  have hsC : ∀ t, sC t ≤ g ^ 2 * σ * (5 * mC * t - M t) := by
    intro t
    induction t with
    | zero => simp [hM, h.C0]
    | succ t ih =>
        rw [h.C t, ← flow_sym h t]
        simp only [hM, sum_range_succ] at ih ⊢
        have h1 := lw_le_one (sC t)
        have : σ * mC * lw (sC t) * (5 * g ^ 2) ≤ σ * mC * (5 * g ^ 2) := by
          have : 0 ≤ σ * mC * (5 * g ^ 2) := by positivity
          nlinarith
        push_cast
        nlinarith
  have hx0 : 0 ≤ lam * m * t := by positivity
  have hlog : lam * m * t / (1 + lam * m * t) ≤ lam * M t := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + lam * m * t by linarith)
    have h2 : Real.log (1 + lam * m * t) ≤ lam * M t := by
      rw [Real.log_le_iff_le_exp (by linarith)]; exact hexp t
    have h3 : 1 - (1 + lam * m * t)⁻¹ = lam * m * t / (1 + lam * m * t) := by
      field_simp; ring
    linarith
  have hy : lam * mC * t ≤ 1 / 10 := by rw [hlam]; nlinarith
  have hkey : 5 * mC * t ≤ M t := by
    have hy0 : 0 ≤ lam * mC * t := by positivity
    have hxy : 10 * (lam * mC * t) ≤ lam * m * t := by
      have : 0 ≤ lam * t := by positivity
      nlinarith
    have hfrac : 5 * (lam * mC * t) ≤ lam * m * t / (1 + lam * m * t) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have : lam * (5 * mC * t) ≤ lam * M t := by nlinarith
    exact le_of_mul_le_mul_left this hl0
  have := hsC t
  have : 0 ≤ g ^ 2 * σ := by positivity
  nlinarith

end flow

end LongTails.Proofs.SeparatorConstantStepScores
