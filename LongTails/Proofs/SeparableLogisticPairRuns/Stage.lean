import LongTails.Proofs.SeparableLogisticPairRuns.Orbit

namespace LongTails.Proofs.SeparableLogisticPairRuns.Plan

open Real Set

variable {P : Plan}

variable (P) in
noncomputable def level : ℝ := 1 / (1 + 2 * P.top)

variable (P) in
def Alive (w : Scores) : Prop :=
  P.level ≤ wt (w.y + w.u) ∨ P.level ≤ wt (w.y - (1 - P.δ) * w.u)

lemma alive_of_odds {θ : ℝ} (h : θ ∈ Range) {w : Scores} (cap : exp w.y ≤ 2 * P.top) :
    P.Alive w := by
  have t : P.level ≤ wt w.y :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (Model.pair_alive (F := P.model h) (w := w)).imp t.trans t.trans

structure Rise {θ : ℝ} (h : θ ∈ Range) (n : ℕ) (f C : ℝ) (j : ℕ) (w : Scores) : Prop where
  calm : (P.model h).Calm w
  y_ge : -(3 * P.β + 1) ≤ w.y
  grow : f + 2/10 * P.β * j ≤ exp w.y + w.y
  cap : exp w.y ≤ C + 4 * P.β * j
  pot : (P.model h).Ψ w ≤ 2 * (P.M θ * P.β) * (n + 1) + 10^5

abbrev Good {θ : ℝ} (h : θ ∈ Range) (n j : ℕ) (w : Scores) : Prop :=
  P.Rise h n P.floor (100 * (1 + P.β) * P.N) j w

lemma Rise.next {θ : ℝ} {h : θ ∈ Range} {n j : ℕ} {f C : ℝ} {w : Scores}
    (G : P.Rise h n f C j w) (hC : 100 * (1 + P.β) * exp P.β ≤ C)
    (hu : |w.u| ≤ 1) : P.Rise h n f C (j + 1) ((P.model h).next w) := by
  have b := P.β_pos
  have up := G.calm.y_step hu
  have q0 := ((P.model h).q_mem (w := w)).1
  have rise : w.y ≤ ((P.model h).next w).y := by
    have : 0 < P.β * (P.model h).q w := mul_pos b q0
    have s : 8/10 * (P.β * (P.model h).q w) ≤ ((P.model h).next w).y - w.y := up.1
    linarith
  have low := G.calm.odds_lower hu
  change exp w.y + w.y + 2/10 * P.β ≤ _ at low
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have jb := mul_nonneg b.le j0
  refine ⟨G.calm.next hu, G.y_ge.trans rise, ?_, ?_, (G.calm.Ψ_step hu).trans G.pot⟩
  · push_cast
    linarith [G.grow]
  · have base : 100 * (1 + P.β) * exp P.β ≤ C + 4 * P.β * j := by linarith
    have t := (G.calm.odds_upper hu base G.cap).1
    change _ ≤ _ + 4 * P.β at t
    push_cast
    linarith

lemma Rise.top_le {θ : ℝ} {h : θ ∈ Range} {n j : ℕ} {f C : ℝ} {w : Scores}
    (G : P.Rise h n f C j w) (hj : C + 4 * P.β * j ≤ P.top) :
    exp w.y ≤ P.top ∧ exp |w.y| ≤ P.top := by
  refine ⟨G.cap.trans hj, ?_⟩
  rcases abs_cases w.y with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact G.cap.trans hj
  · exact (exp_le_exp.mpr (by linarith [G.y_ge])).trans P.beta_top

lemma run_top {j : ℕ} (hj : j ≤ P.N) :
    100 * (1 + P.β) * P.N + 4 * P.β * j ≤ P.top := by
  have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ P.N) P.β_pos.le
  have n0 := mul_pos P.β_pos P.N_pos
  unfold top
  linarith [P.N_pos]

lemma base_cap : 100 * (1 + P.β) * exp P.β ≤ 100 * (1 + P.β) * P.N := by
  have b := P.β_pos
  exact mul_le_mul_of_nonneg_left (by linarith [P.exp_beta, exp_pos P.β]) (by linarith)

structure Climb (P : Plan) (t n : ℕ) (f C : ℝ) (j : ℕ) (l r : ℝ) : Prop where
  sub : Icc l r ⊆ Range
  cross : Crossing (fun θ => (P.orb t θ).u) l r (-1) 1
  good : ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l r → P.Rise h n f C j (P.orb t θ)
  past : ∀ θ ∈ Icc l r, ∀ i < t, P.Alive (P.orb i θ)

abbrev Stage (P : Plan) (t n j : ℕ) (l r : ℝ) : Prop :=
  Climb P t n P.floor (100 * (1 + P.β) * P.N) j l r

lemma cross_next {t : ℕ} {l r d d' : ℝ} (sub : Icc l r ⊆ Range) (hd : 1 ≤ d)
    (hd' : 0 ≤ d') (two : d' ≤ 2 * d) (dB : 80 * d ≤ P.B)
    (C : Crossing (fun θ => (P.orb t θ).u) l r (-d) d)
    (D0 : ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l r → 0 ≤ (P.model h).D (P.orb t θ) ∧
      0 ≤ (P.model h).D (P.orb t θ) + 2 * (P.orb t θ).y ∧ 80 * exp |(P.orb t θ).y| ≤ P.B) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧
      Crossing (fun θ => (P.orb (t + 1) θ).u) l' r' (-d') d' := by
  have lm : l ∈ Icc l r := ⟨le_rfl, C.order⟩
  have rm : r ∈ Icc l r := ⟨C.order, le_rfl⟩
  have L := D0 l (sub lm) lm
  have R := D0 r (sub rm) rm
  have eL := Model.expand (F := P.model (sub lm)) hd dB L.1 L.2.1 L.2.2
  have eR := Model.expand (F := P.model (sub rm)) hd dB R.1 R.2.1 R.2.2
  rw [← orb_next] at eL eR
  apply trim C.order (P.orb_continuous (t + 1)).1.continuousOn (by linarith)
  rcases C.ends with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨by linarith [eL.2 a], by linarith [eR.1 b]⟩
  · exact Or.inl ⟨by linarith [eL.1 a], by linarith [eR.2 b]⟩

lemma abs_of_cross {t : ℕ} {l r d θ : ℝ} (C : Crossing (fun θ => (P.orb t θ).u) l r (-d) d)
    (h : θ ∈ Icc l r) : |(P.orb t θ).u| ≤ d := abs_le.mpr (C.inside θ h)

lemma Climb.step {t n j : ℕ} {f C l r : ℝ} (S : Climb P t n f C j l r)
    (hC : 100 * (1 + P.β) * exp P.β ≤ C) (hj : C + 4 * P.β * j ≤ P.top) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Climb P (t + 1) n f C (j + 1) l' r' := by
  have room := P.top_room
  have large := P.top_large
  obtain ⟨l', r', sub, X⟩ := cross_next (d' := 1) S.sub le_rfl zero_le_one (by norm_num)
    (by linarith) S.cross (fun θ h m => by
      have G := S.good θ h m
      have D0 : 0 ≤ (P.model h).D (P.orb t θ) := by linarith [G.calm.D_ge]
      exact ⟨D0, G.calm.lift.mate D0, by linarith [(G.top_le hj).2]⟩)
  refine ⟨l', r', sub, sub.trans S.sub, X, fun θ h m => ?_, fun θ m i hi => ?_⟩
  · rw [orb_next h]
    exact (S.good θ h (sub m)).next hC (abs_of_cross S.cross (sub m))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
    · exact S.past θ (sub m) i q
    · exact alive_of_odds (S.sub (sub m))
        (((S.good θ (S.sub (sub m)) (sub m)).top_le hj).1.trans (by linarith))

lemma Climb.run {t n : ℕ} {f C l r : ℝ} (S : Climb P t n f C 0 l r)
    (hC : 100 * (1 + P.β) * exp P.β ≤ C) {j : ℕ} (hj : C + 4 * P.β * j ≤ P.top) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Climb P (t + j) n f C j l' r' := by
  induction j with
  | zero => exact ⟨l, r, subset_rfl, S⟩
  | succ j ih =>
    have b := P.β_pos
    push_cast at hj
    have hj' : C + 4 * P.β * j ≤ P.top := by linarith
    obtain ⟨l₁, r₁, s₁, S₁⟩ := ih hj'
    obtain ⟨l₂, r₂, s₂, S₂⟩ := S₁.step hC hj'
    exact ⟨l₂, r₂, s₂.trans s₁, S₂⟩

end LongTails.Proofs.SeparableLogisticPairRuns.Plan
