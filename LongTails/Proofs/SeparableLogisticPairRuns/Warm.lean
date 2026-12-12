import LongTails.Proofs.SeparableLogisticPairRuns.Return

namespace LongTails.Proofs.SeparableLogisticPairRuns.Plan

open Real Set

variable {P : Plan}

structure Warm {θ : ℝ} (h : θ ∈ Range) (i : ℕ) (w : Scores) : Prop where
  lift : (P.model h).Lift w
  W_ge : P.M θ * P.β ≤ w.W
  W_le : w.W ≤ P.M θ * P.β * (2 + i)
  y_le : |w.y| ≤ 3 * P.β * (1 + i)
  D_ge : min 5 (P.M θ * P.β * i / 8000) ≤ (P.model h).D w

section warm

variable {θ : ℝ} {h : θ ∈ Range} {i : ℕ} {w : Scores}

lemma Warm.D_nonneg (H : P.Warm h i w) : 0 ≤ (P.model h).D w := by
  have m : 0 < P.M θ * P.β := mul_pos (P.model h).M_pos P.β_pos
  exact (le_min (by norm_num) (by positivity)).trans H.D_ge

lemma Warm.exp_le (H : P.Warm h i w) (small : 3 * P.β * (1 + i) ≤ 1/100) :
    exp |w.y| ≤ 3 :=
  (exp_le_exp.mpr (H.y_le.trans (by linarith))).trans exp_one_lt_three.le

lemma Warm.next (H : P.Warm h i w) (small : 3 * P.β * (1 + i) ≤ 1/100) (hu : |w.u| ≤ 1) :
    P.Warm h (i + 1) ((P.model h).next w) := by
  have β0 := P.β_pos
  have D0 := H.D_nonneg
  set F := P.model h with hF
  have m : 0 < P.M θ * P.β := mul_pos F.M_pos β0
  obtain ⟨q0, q1⟩ := F.q_mem (w := w)
  obtain ⟨r0, r1⟩ := F.r_mem (w := w)
  have k0 := F.k_mem.1
  have k1 := F.k_mem.2
  have W' : (F.next w).W = w.W + P.M θ * P.β * F.r w := rfl
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have mr := mul_pos m r0
  have mr1 := mul_lt_mul_of_pos_left r1 m
  refine ⟨H.lift.next, ?_, ?_, ?_, ?_⟩
  · rw [W']; linarith [H.W_ge]
  · rw [W']; push_cast; linarith [H.W_le]
  · have step : |(F.next w).y - w.y| ≤ 3 * P.β := by
      rw [show (F.next w).y - w.y = P.β * (F.q w - F.k * F.r w) by
        change w.y + P.β * (F.q w - F.k * F.r w) - w.y = _; ring, abs_mul, abs_of_pos β0]
      have : |F.q w - F.k * F.r w| ≤ 3 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      nlinarith
    have tri := abs_sub_abs_le_abs_sub (F.next w).y w.y
    push_cast
    linarith [H.y_le]
  · by_cases five : 5 ≤ F.D w
    · have C : F.Calm w := ⟨H.lift, five, H.W_ge⟩
      exact (min_le_left _ _).trans (C.next hu).D_ge
    · push Not at five
      have old : P.M θ * P.β * i / 8000 ≤ F.D w := by
        rcases min_le_iff.mp H.D_ge with a | a
        · exact absurd a (not_le.mpr five)
        · exact a
      have ratio : F.q w ≤ 1000 * F.r w := ratio_lower F.shape hu (by linarith)
      have q4 : 1/4 ≤ F.q w := by
        apply one_div_le_one_div_of_le (by positivity)
        have arg : w.y - F.a * w.u ≤ 1 + 1/100 := by
          nlinarith [F.shape.a_mem.1, F.shape.a_mem.2, (abs_le.mp hu).1, (abs_le.mp hu).2,
            (abs_le.mp H.y_le).2]
        have e : exp (1 + 1/100 : ℝ) ≤ 3 := by
          have t := abs_exp_sub_one_sub_id_le (x := (1/100 : ℝ)) (by norm_num [abs_of_pos])
          have u := (abs_le.mp t).2
          norm_num at u
          rw [exp_add]
          nlinarith [exp_one_lt_d9, exp_pos (1:ℝ)]
        linarith [exp_le_exp.mpr arg]
      have kA := mul_nonneg (by linarith : 0 ≤ F.k) (by linarith [F.A_mem.1] : 0 ≤ F.A)
      have big : 10^5 ≤ F.M := F.M_big
      have gain : F.M / 8000 ≤ (F.M + F.k * F.A) * F.r w - F.A * F.q w := by
        have a := mul_le_mul_of_nonneg_left ratio F.M_pos.le
        have b := mul_le_mul_of_nonneg_left q4 (by linarith : 0 ≤ F.M / 2000)
        have c := mul_le_mul_of_nonneg_right F.A_mem.2 q0.le
        have d := mul_le_mul_of_nonneg_right big q0.le
        linarith [mul_nonneg kA r0.le]
      refine (min_le_right _ _).trans ?_
      rw [Model.D_next]
      have g := mul_le_mul_of_nonneg_left gain β0.le
      change _ ≤ F.D w + P.β * _
      have e : P.M θ * P.β * ((i + 1 : ℕ):ℝ) / 8000 =
          P.M θ * P.β * i / 8000 + P.β * (F.M / 8000) := by
        change _ = _ + P.β * (P.M θ / 8000); push_cast; ring
      rw [e]
      linarith

end warm

structure WarmStage (P : Plan) (t i : ℕ) (l r : ℝ) : Prop where
  sub : Icc l r ⊆ Range
  cross : Crossing (fun θ => (P.orb t θ).u) l r (-1) 1
  good : ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l r → P.Warm h i (P.orb t θ)
  past : ∀ θ ∈ Icc l r, ∀ k < t, P.Alive (P.orb k θ)

lemma WarmStage.run {t : ℕ} {l r : ℝ} (S : WarmStage P t 0 l r) {i : ℕ}
    (small : 3 * P.β * (1 + i) ≤ 1/100) : ∃ l' r', WarmStage P (t + i) i l' r' := by
  have big := P.B_large
  have large := P.top_large
  induction i with
  | zero => exact ⟨l, r, S⟩
  | succ i ih =>
    have b := P.β_pos
    push_cast at small
    have small' : 3 * P.β * (1 + i) ≤ 1/100 := by linarith
    obtain ⟨l₁, r₁, S₁⟩ := ih small'
    obtain ⟨l₂, r₂, s₂, X⟩ := cross_next (d' := 1) S₁.sub le_rfl zero_le_one (by norm_num)
      (by linarith) S₁.cross (fun θ h m => by
        have G := S₁.good θ h m
        exact ⟨G.D_nonneg, G.lift.mate G.D_nonneg, by linarith [G.exp_le small']⟩)
    refine ⟨l₂, r₂, s₂.trans S₁.sub, X, fun θ h m => ?_, fun θ m k hk => ?_⟩
    · rw [← add_assoc, orb_next h]
      exact (S₁.good θ h (s₂ m)).next small' (abs_of_cross S₁.cross (s₂ m))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with q | rfl
      · exact S₁.past θ (s₂ m) k q
      · have h := S₁.sub (s₂ m)
        exact alive_of_odds h (((exp_le_exp.mpr (le_abs_self _)).trans
          ((S₁.good θ h (s₂ m)).exp_le small')).trans (by linarith))

lemma WarmStage.climb {t i : ℕ} {l r : ℝ} (S : WarmStage P t i l r)
    (five : ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l r → 5 ≤ (P.model h).D (P.orb t θ))
    (y : ∀ θ ∈ Icc l r, |(P.orb t θ).y| ≤ 3 * P.β + 1 ∧ exp (P.orb t θ).y ≤ 3)
    (pot : ∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l r →
      (P.model h).Ψ (P.orb t θ) ≤ 2 * (P.M θ * P.β) + 10^5) :
    Climb P t 0 (-(3 * P.β + 1)) ((1 + P.β) * P.N) 0 l r := by
  have b := P.β_pos
  refine ⟨S.sub, S.cross, fun θ h m => ?_, S.past⟩
  have G := S.good θ h m
  obtain ⟨y1, y2⟩ := y θ m
  refine ⟨⟨G.lift, five θ h m, G.W_ge⟩, (abs_le.mp y1).1, ?_, ?_, ?_⟩
  · push_cast
    linarith [exp_pos (P.orb t θ).y, (abs_le.mp y1).1]
  · push_cast
    nlinarith [P.N_large, mul_pos b P.N_pos]
  · push_cast
    linarith [pot θ h m]

lemma Climb.ready {t : ℕ} {l r : ℝ}
    (S : Climb P t 0 (-(3 * P.β + 1)) ((1 + P.β) * P.N) 0 l r) :
    ∃ t' l' r', Stage P t' 0 0 l' r' := by
  have b := P.β_pos
  have n := P.N_pos
  have big := P.N_large
  have bn := mul_pos b n
  have m := P.mild_β
  have e3 := add_one_le_exp (3 * P.β)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈P.N / P.β⌉₊ := ⟨_, rfl⟩
  have j1 : (P.N:ℝ) ≤ P.β * j := by
    have := Nat.le_ceil (P.N / P.β)
    rw [← hj, div_le_iff₀ b] at this
    linarith
  have j2 : P.β * j ≤ P.N + P.β := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ P.N / P.β)).le
    rw [← hj] at this
    have t := mul_le_mul_of_nonneg_left this b.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ b.ne'] at t
  have hC : 100 * (1 + P.β) * exp P.β ≤ (1 + P.β) * P.N := by
    have := mul_le_mul_of_nonneg_left P.exp_beta (by linarith : 0 ≤ 1 + P.β)
    linarith
  obtain ⟨l', r', _, T⟩ := S.run hC (j := j) (by unfold top; linarith)
  refine ⟨t + j, l', r', T.sub, T.cross, fun θ h m => ?_, T.past⟩
  have G := T.good θ h m
  refine ⟨G.calm, G.y_ge, ?_, ?_, G.pot⟩
  · have := P.floor_spec.2.1
    have := G.grow
    push_cast
    linarith
  · have := G.cap
    push_cast
    linarith

end LongTails.Proofs.SeparableLogisticPairRuns.Plan
