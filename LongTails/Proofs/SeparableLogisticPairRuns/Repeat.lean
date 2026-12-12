import LongTails.Proofs.SeparableLogisticPairRuns.Warm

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

lemma Climb.return {t n : ℕ} {l r : ℝ} (S : Stage P t n P.N l r) (hn : n ≤ P.L) :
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
    (P.Warm h 0 (P.orb 4 θ) ∧ P.M θ * P.β ≤ (P.model h).D (P.orb 4 θ) ∧
      (P.orb 4 θ).y ≤ 0 ∧ (P.model h).Ψ (P.orb 4 θ) ≤ 2 * (P.M θ * P.β)) ∧ |(P.orb 4 θ).u - P.B * (1 - 3/2 * θ)| ≤ P.B / 1000 ∧
      ∀ i < 4, P.Alive (P.orb i θ) := by
  have b := P.B_pos
  have β0 := P.β_pos
  have S := sharp (P := P) h
  set F := P.model h with hF
  have m : 0 < P.M θ * P.β := mul_pos F.M_pos β0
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
  have D1 : P.M θ * P.β ≤ F.D (P.orb 4 θ) := by
    change _ ≤ (P.orb 4 θ).W - (7 - θ) * (P.orb 4 θ).y
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith [h.2] : 0 ≤ 7 - θ) yhigh
    linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, D1, yhigh, ?_⟩, ?_, ?_⟩
  · have base : F.Lift (P.orb 0 θ) := ⟨le_rfl, by rw [zero]; simp⟩
    have := base.next.next.next.next
    rwa [← orb_four h] at this
  · linarith
  · push_cast; linarith
  · push_cast; rw [abs_le]; constructor <;> linarith
  · refine (min_le_right _ _).trans (le_trans ?_ D1)
    push_cast; linarith
  · have y := mul_le_mul_of_nonneg_left ylow (by have := F.M_pos; change 0 < P.M θ at this; positivity :
      0 ≤ 4/100 * P.M θ)
    change (P.orb 4 θ).W - 4/100 * P.M θ * (P.orb 4 θ).y ≤ _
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

lemma Warm.pot {θ : ℝ} {h : θ ∈ Range} {i : ℕ} {w : Scores} (H : P.Warm h i w) :
    (P.model h).Ψ w ≤ P.M θ * P.β * (212/100 + 112/100 * i) := by
  have m := (P.model h).M_pos
  change 0 < P.M θ at m
  have y := mul_le_mul_of_nonneg_left (abs_le.mp H.y_le).1 (by positivity : 0 ≤ 4/100 * P.M θ)
  change w.W - 4/100 * P.M θ * w.y ≤ _
  linarith [H.W_le]

lemma start : ∃ t l r, Stage P t 0 0 l r := by
  have big := P.B_large
  have β0 := P.β_pos
  have ε0 := P.ε_pos
  have ε1 := P.ε_le
  have lo : (65/100 : ℝ) ∈ Range := ⟨le_rfl, by norm_num⟩
  have hi : (68/100 : ℝ) ∈ Range := ⟨by norm_num, le_rfl⟩
  have a := (abs_le.mp (start_point (P := P) lo).2.1).1
  have c := (abs_le.mp (start_point (P := P) hi).2.1).2
  obtain ⟨l, r, s, C⟩ := trim (α := -1) (β := 1) (by norm_num : (65/100 : ℝ) ≤ 68/100)
    (P.orb_continuous 4).1.continuousOn (by norm_num) (Or.inr ⟨by linarith, by linarith⟩)
  have S : WarmStage P 4 0 l r := ⟨s, C, fun θ h _ => (start_point h).1.1,
    fun θ m => (start_point (s m)).2.2⟩
  by_cases hot : P.ε ≤ P.β
  · refine (S.climb (fun θ h _ => ?_) (fun θ m => ?_)
      (fun θ h m => ?_)).ready
    · refine le_trans ?_ (start_point h).1.2.1
      have t : 39 ≤ P.M θ * P.ε := by
        have := (P.M_mem h).1
        rwa [div_le_iff₀ ε0] at this
      have : P.M θ * P.ε ≤ P.M θ * P.β := mul_le_mul_of_nonneg_left hot (P.model h).M_pos.le
      linarith
    · have y := (S.good θ (s m) m).y_le
      push_cast at y
      exact ⟨by linarith, (exp_le_one_iff.mpr (start_point (s m)).1.2.2.1).trans (by norm_num)⟩
    · linarith [(start_point (P := P) h).1.2.2.2]
  · push Not at hot
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌈1100 * P.ε / P.β⌉₊ := ⟨_, rfl⟩
    have i1 : 1100 * P.ε ≤ P.β * i := by
      have := Nat.le_ceil (1100 * P.ε / P.β)
      rw [← hi, div_le_iff₀ β0] at this
      linarith
    have i2 : P.β * i ≤ 1101 * P.ε := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1100 * P.ε / P.β)).le
      rw [← hi] at this
      have t := mul_le_mul_of_nonneg_left this β0.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ β0.ne'] at t
      linarith
    have small : 3 * P.β * (1 + i) ≤ 1/100 := by linarith
    obtain ⟨l', r', T⟩ := S.run small
    refine (T.climb (fun θ h m => ?_) (fun θ m => ?_) (fun θ h m => ?_)).ready
    · refine (le_min le_rfl ?_).trans (T.good θ h m).D_ge
      have M0 := (P.M_mem h).1
      rw [div_le_iff₀ ε0] at M0
      have k := mul_le_mul_of_nonneg_left i1 (P.model h).M_pos.le
      change P.M θ * _ ≤ P.M θ * _ at k
      linarith
    · have G := T.good θ (T.sub m) m
      exact ⟨by linarith [G.y_le], (exp_le_exp.mpr (le_abs_self _)).trans (G.exp_le small)⟩
    · have p := (T.good θ h m).pot
      have M1 := (P.M_mem h).2
      have m0 : 0 < P.M θ := (P.model h).M_pos
      have e : P.M θ * P.ε ≤ 41 := by rwa [le_div_iff₀ ε0] at M1
      have k := mul_le_mul_of_nonneg_left i2 m0.le
      have z := mul_le_mul_of_nonneg_left hot.le m0.le
      have := mul_pos m0 β0
      linarith

lemma cycles {n : ℕ} (hn : n ≤ P.L) : ∃ t l r, n * P.N ≤ t ∧ Stage P t n 0 l r := by
  induction n with
  | zero =>
    obtain ⟨t, l, r, S⟩ := start (P := P)
    exact ⟨t, l, r, by simp, S⟩
  | succ n ih =>
    obtain ⟨t, l, r, ht, S⟩ := ih (by omega)
    obtain ⟨l₁, r₁, _, S₁⟩ := S.run P.base_cap (run_top le_rfl)
    obtain ⟨l₂, r₂, S₂⟩ := S₁.return (by omega)
    exact ⟨_, l₂, r₂, by rw [add_mul, one_mul]; omega, S₂⟩

theorem alive : ∃ θ ∈ Range, ∀ i < P.L * P.N, P.Alive (P.orb i θ) := by
  obtain ⟨t, l, r, ht, S⟩ := cycles (P := P) le_rfl
  exact ⟨l, S.sub ⟨le_rfl, S.cross.order⟩, fun i hi =>
    S.past l ⟨le_rfl, S.cross.order⟩ i (by omega)⟩

end LongTails.Proofs.SeparableLogisticPairRuns.Plan
