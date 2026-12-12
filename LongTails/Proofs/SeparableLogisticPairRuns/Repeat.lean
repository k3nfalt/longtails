import LongTails.Proofs.SeparableLogisticPairRuns.Return

namespace LongTails.Proofs.SeparableLogisticPairRuns.Plan

open Real Set

variable {P : Plan}

lemma wt_large {x : ℝ} (h : x ≤ 0) : 40/100 ≤ wt x := by
  unfold wt
  rw [le_div_iff₀ (by positivity)]
  linarith [exp_le_one_iff.mpr h]

lemma wt_small {x : ℝ} (h : 2 ≤ x) : wt x ≤ 27/100 := by
  have q := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x)
  unfold wt
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma choose_weight {t n : ℕ} {l r : ℝ} (S : Stage P t n P.N l r) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧
      Crossing (fun θ => wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u))
        l' r' (27/100) (40/100) ∧
      ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l' r' →
        P.Near h P.J (P.orb t θ) (P.orb (t + P.J) θ) ∧ |(P.orb (t + P.J) θ).u| ≤ 2^P.J ∧
        ∀ k < t + P.J, P.Alive (P.orb k θ) := by
  obtain ⟨l₁, r₁, s₁, C, H, A⟩ := S.widen le_rfl
  have wide := P.log_top_le
  have top1 : 0 < P.top := by linarith [P.top_large]
  have L0 : 0 ≤ log P.top := log_nonneg (by linarith [P.top_large])
  have δ1 := P.δ_le
  have ybound : ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l₁ r₁ →
      |(P.orb (t + P.J) θ).y| ≤ log P.top + 1 := by
    intro θ h m
    have e := ((H θ h m).top_le (S.good θ h (s₁ m)) le_rfl).2
    rw [← le_log_iff_exp_le (by linarith), log_mul (by norm_num) top1.ne'] at e
    linarith [log_two_lt_d9]
  have lm : l₁ ∈ Icc l₁ r₁ := ⟨le_rfl, C.order⟩
  have rm : r₁ ∈ Icc l₁ r₁ := ⟨C.order, le_rfl⟩
  have up {θ : ℝ} (m : θ ∈ Icc l₁ r₁) (e : (P.orb (t + P.J) θ).u = 2^P.J) :
      40/100 ≤ wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u) := by
    apply wt_large
    have y := (abs_le.mp (ybound θ (S.sub (s₁ m)) m)).2
    rw [e]
    nlinarith
  have down {θ : ℝ} (m : θ ∈ Icc l₁ r₁) (e : (P.orb (t + P.J) θ).u = -2^P.J) :
      wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u) ≤ 27/100 := by
    apply wt_small
    have y := (abs_le.mp (ybound θ (S.sub (s₁ m)) m)).1
    rw [e]
    nlinarith
  have cont := P.orb_continuous (t + P.J)
  have hu := cont.1
  have hy := cont.2.1
  obtain ⟨l₂, r₂, s₂, C₂⟩ := trim (α := 27/100) (β := 40/100) C.order
    (by fun_prop : Continuous (fun θ =>
      wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u))).continuousOn
    (by norm_num) (by
      rcases C.ends with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨down lm a, up rm b⟩
      · exact Or.inr ⟨up lm a, down rm b⟩)
  exact ⟨l₂, r₂, s₂.trans s₁, C₂, fun θ h m =>
    ⟨H θ h (s₂ m), abs_of_cross C (s₂ m), A θ (s₂ m)⟩⟩

lemma orb_four {θ : ℝ} (h : θ ∈ Range) (t : ℕ) :
    P.orb (t + 4) θ = (P.model h).next ((P.model h).next ((P.model h).next
      ((P.model h).next (P.orb t θ)))) := by
  rw [show t + 4 = t + 1 + 1 + 1 + 1 by ring, orb_next h, orb_next h, orb_next h, orb_next h]

lemma Stage.return {t n : ℕ} {l r : ℝ} (S : Stage P t n P.N l r) (hn : n ≤ P.L) :
    ∃ l' r', Stage P (t + P.J + 4) (n + 1) 0 l' r' := by
  obtain ⟨l₁, r₁, s₁, C, H⟩ := choose_weight S
  have big := P.B_large
  have R := fun θ (h : θ ∈ Range) (m : θ ∈ Icc l₁ r₁) =>
    return_moves (S.good θ h (s₁ m)) (H θ h m).1 hn (H θ h m).2.1 (C.inside θ m)
  have lm : l₁ ∈ Icc l₁ r₁ := ⟨le_rfl, C.order⟩
  have rm : r₁ ∈ Icc l₁ r₁ := ⟨C.order, le_rfl⟩
  have up {θ : ℝ} (m : θ ∈ Icc l₁ r₁)
      (e : wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u) = 27/100) :
      1 ≤ (P.orb (t + P.J + 4) θ).u := by
    have h := S.sub (s₁ m)
    have u := (abs_le.mp (R θ h m).1).1
    rw [← orb_four h] at u
    change _ ≤ (P.orb (t + P.J + 4) θ).u - P.B * (1 - θ - wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u)) at u
    rw [e] at u
    nlinarith [h.2]
  have down {θ : ℝ} (m : θ ∈ Icc l₁ r₁)
      (e : wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u) = 40/100) :
      (P.orb (t + P.J + 4) θ).u ≤ -1 := by
    have h := S.sub (s₁ m)
    have u := (abs_le.mp (R θ h m).1).2
    rw [← orb_four h] at u
    change (P.orb (t + P.J + 4) θ).u - P.B * (1 - θ - wt ((P.orb (t + P.J) θ).y - (1 - P.δ) * (P.orb (t + P.J) θ).u)) ≤ _ at u
    rw [e] at u
    nlinarith [h.1]
  obtain ⟨l₂, r₂, s₂, C₂⟩ := trim (α := -1) (β := 1) C.order
    (P.orb_continuous (t + P.J + 4)).1.continuousOn (by norm_num) (by
      rcases C.ends with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨up lm a, down rm b⟩
      · exact Or.inl ⟨down lm a, up rm b⟩)
  refine ⟨l₂, r₂, s₂.trans (s₁.trans S.sub), C₂, fun θ h m => ?_, fun θ m i hi => ?_⟩
  · obtain ⟨_, y0, y1, W0, W1, _⟩ := R θ h (s₂ m)
    rw [orb_four h]
    exact (S.good θ h (s₁ (s₂ m))).renew (H θ h (s₂ m)).1.lift.next.next.next.next y0 y1 W0 W1
  · have h := S.sub (s₁ (s₂ m))
    obtain ⟨_, _, _, _, _, a0, a1, a2, a3⟩ := R θ h (s₂ m)
    by_cases early : i < t + P.J
    · exact (H θ h (s₂ m)).2.2 i early
    obtain rfl | rfl | rfl | rfl : i = t + P.J ∨ i = t + P.J + 1 ∨ i = t + P.J + 1 + 1 ∨
        i = t + P.J + 1 + 1 + 1 := by omega
    · exact a0
    · rw [orb_next h]; exact a1
    · rw [orb_next h, orb_next h]; exact a2
    · rw [orb_next h, orb_next h, orb_next h]; exact a3

lemma start_point {θ : ℝ} (h : θ ∈ Range) :
    P.Good h 0 0 (P.orb 4 θ) ∧ |(P.orb 4 θ).u - P.B * (1 - 3/2 * θ)| ≤ P.B / 1000 ∧
      ∀ i < 4, P.Alive (P.orb i θ) := by
  have b := P.B_pos
  have β0 := P.β_pos
  have S := sharp (P := P) h
  set F := P.model h with hF
  have m : 0 < P.M θ * P.β := mul_pos F.M_pos β0
  have m39 := lift_heat (P := P) h
  have half : wt 0 = 1/2 := by unfold wt; norm_num
  have zero : P.orb 0 θ = ⟨0, 0, 0⟩ := rfl
  have one : P.orb 1 θ = ⟨-(θ/2) * P.B, P.β * (θ - 2) / 2, P.M θ * P.β / 2⟩ := by
    have step := P.orb_succ 0 θ
    rw [zero] at step
    refine step.trans ?_
    simp only [raw, mul_zero, sub_zero, add_zero, half]
    congr 1 <;> ring
  have u1 : (P.orb 1 θ).u = -(θ/2) * P.B := by rw [one]
  have y1 : (P.orb 1 θ).y = P.β * (θ - 2) / 2 := by rw [one]
  have W1 : (P.orb 1 θ).W = P.M θ * P.β / 2 := by rw [one]
  have tilt : P.β ≤ P.B / 10^4 := S.tilt
  have lift : P.M θ * P.β ≤ P.B / 1000 := S.lift
  have t1 := mul_le_mul_of_nonneg_left h.1 β0.le
  have t2 := mul_le_mul_of_nonneg_left h.2 β0.le
  have hu : |(P.orb 1 θ).u + θ/2 * F.B| ≤ F.B / 1000 := by
    rw [u1]
    change |_ + θ/2 * P.B| ≤ P.B / 1000
    rw [show -(θ/2) * P.B + θ/2 * P.B = 0 by ring, abs_zero]
    positivity
  have hy : |(P.orb 1 θ).y| ≤ F.B / 2000 := by
    rw [y1]
    change _ ≤ P.B / 2000
    rw [abs_le]; constructor <;> linarith
  have R := F.reset S (ρ := θ/2) ⟨by linarith [h.1], by linarith [h.2]⟩ hu hy
    (by rw [W1]; positivity) (by rw [W1]; change _ ≤ 25/100 * P.B; linarith)
  rw [← orb_next h, ← orb_next h, ← orb_next h] at R
  change |(P.orb 4 θ).u - _| ≤ _ ∧ |(P.orb 4 θ).y - _| ≤ _ ∧ _ ≤ (P.orb 4 θ).W ∧
    (P.orb 4 θ).W ≤ _ ∧ _ at R
  obtain ⟨Au, Ay, Wl, Wu, a1, a2, a3⟩ := R
  have e1 : exp (-(F.B / 10)) ≤ 1/10^6 := S.tail
  generalize exp (-(F.B / 10)) = e at *
  have eB : 9 * e * F.B ≤ P.B / 10^5 := by
    have := mul_le_mul_of_nonneg_right e1 b.le
    change 9 * e * P.B ≤ _; linarith
  have eβ : 9 * e * F.β ≤ P.β / 10^5 := by
    have := mul_le_mul_of_nonneg_right e1 β0.le
    change 9 * e * P.β ≤ _; linarith
  have eM : e * (P.M θ * P.β) ≤ 1/10^6 * (P.M θ * P.β) := mul_le_mul_of_nonneg_right e1 m.le
  obtain ⟨Al, Ar⟩ := abs_le.mp (Au.trans eB)
  obtain ⟨Bl, Br⟩ := abs_le.mp (Ay.trans eβ)
  have Fθ : F.B * (1 - F.θ) = P.B - P.B * θ := by change P.B * (1 - θ) = _; ring
  have Fk : F.β * (1 - F.k) = P.β * θ - 2 * P.β := by
    change P.β * (1 - (3 - θ)) = _; ring
  rw [Fθ, u1] at Al Ar
  rw [Fk, y1] at Bl Br
  change _ + (1 - e) * (P.M θ * P.β) ≤ _ at Wl
  change _ ≤ _ + (1 + 2 * e) * (P.M θ * P.β) at Wu
  rw [W1] at Wl Wu
  have ylow : -(21/10) * P.β ≤ (P.orb 4 θ).y := by linarith
  have yhigh : (P.orb 4 θ).y ≤ 0 := by linarith
  have lev := P.level_le
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have base : F.Lift (P.orb 0 θ) := ⟨le_rfl, by rw [zero]; simp⟩
    have := base.next.next.next.next
    rwa [← orb_four h] at this
  · change 5 ≤ (P.orb 4 θ).W - (7 - θ) * (P.orb 4 θ).y
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith [h.2] : 0 ≤ 7 - θ) yhigh
    linarith
  · change P.M θ * P.β ≤ _
    linarith
  · linarith
  · push_cast
    linarith [exp_pos (P.orb 4 θ).y]
  · have N1 := P.N_one
    have := exp_le_one_iff.mpr yhigh
    push_cast
    nlinarith [mul_pos β0 P.N_pos]
  · have y := mul_le_mul_of_nonneg_left ylow (by have := F.M_pos; change 0 < P.M θ at this; positivity :
      0 ≤ 4/100 * P.M θ)
    change (P.orb 4 θ).W - 4/100 * P.M θ * (P.orb 4 θ).y ≤ _
    push_cast
    linarith
  · rw [abs_le]; constructor <;> linarith
  · intro i hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · refine Or.inl ?_
      rw [zero]
      simp only [add_zero, half]
      linarith
    · exact Or.inl (show P.level ≤ Model.p (P.orb 1 θ) by linarith)
    · exact Or.inr (show P.level ≤ F.q (P.orb 2 θ) by linarith)
    · exact Or.inl (show P.level ≤ Model.p (P.orb 3 θ) by linarith)

lemma start : ∃ l r, Stage P 4 0 0 l r := by
  have big := P.B_large
  have lo : (65/100 : ℝ) ∈ Range := ⟨le_rfl, by norm_num⟩
  have hi : (68/100 : ℝ) ∈ Range := ⟨by norm_num, le_rfl⟩
  have a := (abs_le.mp (start_point (P := P) lo).2.1).1
  have c := (abs_le.mp (start_point (P := P) hi).2.1).2
  obtain ⟨l, r, s, C⟩ := trim (α := -1) (β := 1) (by norm_num : (65/100 : ℝ) ≤ 68/100)
    (P.orb_continuous 4).1.continuousOn (by norm_num) (Or.inr ⟨by linarith, by linarith⟩)
  exact ⟨l, r, s, C, fun θ h _ => (start_point h).1, fun θ m => (start_point (s m)).2.2⟩

lemma cycles {n : ℕ} (hn : n ≤ P.L) : ∃ t l r, n * P.N ≤ t ∧ Stage P t n 0 l r := by
  induction n with
  | zero =>
    obtain ⟨l, r, S⟩ := start (P := P)
    exact ⟨4, l, r, by simp, S⟩
  | succ n ih =>
    obtain ⟨t, l, r, ht, S⟩ := ih (by omega)
    obtain ⟨l₁, r₁, _, S₁⟩ := S.run le_rfl
    obtain ⟨l₂, r₂, S₂⟩ := S₁.return (by omega)
    exact ⟨_, l₂, r₂, by rw [add_mul, one_mul]; omega, S₂⟩

theorem alive : ∃ θ ∈ Range, ∀ i < P.L * P.N, P.Alive (P.orb i θ) := by
  obtain ⟨t, l, r, ht, S⟩ := cycles (P := P) le_rfl
  exact ⟨l, S.sub ⟨le_rfl, S.cross.order⟩, fun i hi =>
    S.past l ⟨le_rfl, S.cross.order⟩ i (by omega)⟩

end LongTails.Proofs.SeparableLogisticPairRuns.Plan
