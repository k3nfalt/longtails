import LongTails.Proofs.SeparableLogisticPairRuns.Stage

namespace LongTails.Proofs.SeparableLogisticPairRuns.Plan

open Real Set

variable {P : Plan}

variable (P) in
noncomputable def τ : ℝ := 100 / (P.β * P.N) + 4 * 2^P.J / P.B

lemma τ_pos : 0 < P.τ := by
  have := mul_pos P.β_pos P.N_pos
  have := P.B_pos
  unfold τ
  positivity

lemma drift_le : P.J * P.τ * (1 + P.β) ≤ 1/10^5 := P.drift

lemma Good.odds_end {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {w : Scores} (G : P.Good h n P.N w) :
    exp (-w.y) ≤ 20 / (P.β * P.N) := by
  have b := P.β_pos
  have bN := mul_pos b P.N_pos
  have g := G.grow
  have l := add_one_le_exp w.y
  have N30 : (30:ℝ) ≤ P.N := by
    have m : exp (3 * P.β) ≤ P.N := P.mild
    have e := add_one_le_exp (3 * P.β)
    by_contra! bad
    have : P.β * P.N ≤ 30 * 30 := by nlinarith [P.N_pos]
    linarith [P.N_large]
  have big : P.β * P.N / 20 ≤ exp w.y := by nlinarith
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
  exact big

structure Near {θ : ℝ} (h : θ ∈ Range) (i : ℕ) (v w : Scores) : Prop where
  lift : (P.model h).Lift w
  y_near : |w.y - v.y| ≤ 3 * P.β * P.τ * i
  W_ge : v.W ≤ w.W
  W_le : w.W ≤ v.W + P.M θ * P.β * P.τ * i

section near

variable {θ : ℝ} {h : θ ∈ Range} {n i : ℕ} {v w : Scores}

lemma Near.small (H : P.Near h i v w) (hi : i ≤ P.J) :
    |w.y - v.y| ≤ P.β / 10^4 ∧ |w.y - v.y| ≤ 1/10^4 ∧ P.τ * i ≤ 1/10^5 := by
  have b := P.β_pos
  have t := P.τ_pos
  have c : (i:ℝ) ≤ P.J := Nat.cast_le.mpr hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have d := P.drift_le
  have s : P.τ * i * (1 + P.β) ≤ 1/10^5 := by
    refine le_trans ?_ d
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have x0 := mul_nonneg t.le i0
  have x1 : P.τ * i ≤ 1/10^5 := by nlinarith
  have xb : P.β * (P.τ * i) ≤ 1/10^5 := by nlinarith
  refine ⟨H.y_near.trans ?_, H.y_near.trans (by linarith), x1⟩
  nlinarith

lemma Near.D_ge (G : P.Good h n P.N v) (H : P.Near h i v w) (hi : i ≤ P.J) :
    4 ≤ (P.model h).D w := by
  have g := G.calm.D_ge
  have s := abs_le.mp (H.small hi).2.1
  have A := (P.model h).A_mem
  have W := H.W_ge
  unfold Model.D at *
  nlinarith [A.1, A.2]

lemma Near.odds (G : P.Good h n P.N v) (H : P.Near h i v w) (hi : i ≤ P.J) :
    exp (-w.y) ≤ 21 / (P.β * P.N) := by
  have e := G.odds_end
  have s := abs_le.mp (H.small hi).2.1
  have f : exp (-(w.y - v.y)) ≤ 105/100 := by
    have q : exp (-(w.y - v.y)) ≤ exp (1/10^4) := exp_le_exp.mpr (by linarith)
    have t := abs_exp_sub_one_sub_id_le (x := (1/10^4 : ℝ)) (by norm_num [abs_of_pos])
    have u := (abs_le.mp t).2
    norm_num at u
    linarith
  have split : exp (-w.y) = exp (-v.y) * exp (-(w.y - v.y)) := by rw [← exp_add]; ring_nf
  have bN := mul_pos P.β_pos P.N_pos
  rw [split]
  calc
    _ ≤ 20 / (P.β * P.N) * (105/100) :=
      mul_le_mul e f (exp_pos _).le (by positivity)
    _ = _ := by ring

lemma Near.top_le (G : P.Good h n P.N v) (H : P.Near h i v w) (hi : i ≤ P.J) :
    exp w.y ≤ 2 * P.top ∧ exp |w.y| ≤ 2 * P.top := by
  have s := abs_le.mp (H.small hi).2.1
  have e : exp (1/10^4 : ℝ) ≤ 2 := by
    have := add_one_le_exp (-(1/10^4 : ℝ))
    rw [exp_neg] at this
    rw [← inv_inv (exp _)]
    exact (inv_le_comm₀ (inv_pos.mpr (exp_pos _)) (by norm_num)).mpr (by linarith)
  have key {x z : ℝ} (g : exp z ≤ P.top) (c : x ≤ z + 1/10^4) : exp x ≤ 2 * P.top := by
    calc
      _ ≤ exp z * exp (1/10^4) := by rw [← exp_add]; exact exp_le_exp.mpr c
      _ ≤ P.top * 2 := mul_le_mul g e (exp_pos _).le ((exp_pos _).le.trans g)
      _ = _ := mul_comm _ _
  refine ⟨key (G.top_le le_rfl) (by linarith), key (G.abs_le le_rfl) ?_⟩
  have := abs_sub_abs_le_abs_sub w.y v.y
  linarith [(H.small hi).2.1]

lemma Near.next (G : P.Good h n P.N v) (H : P.Near h i v w) (hi : i < P.J)
    (hu : |w.u| ≤ 2^P.J) (hu' : |((P.model h).next w).u| ≤ 2^P.J) :
    P.Near h (i + 1) v ((P.model h).next w) := by
  have b := P.B_pos
  have β0 := P.β_pos
  have D4 := H.D_ge G hi.le
  have o := H.odds G hi.le
  have bN := mul_pos β0 P.N_pos
  set F := P.model h
  have q0 := (F.q_mem (w := w)).1
  have r0 := (F.r_mem (w := w)).1
  have R0 : (0:ℝ) < 2^P.J := by positivity
  have RB : 0 < (2:ℝ)^P.J / P.B := by positivity
  have inv : 0 < 1 / (P.β * P.N) := by positivity
  have o' : exp (-w.y) ≤ 21 * (1 / (P.β * P.N)) := by rw [mul_one_div]; exact o
  have tau : P.τ = 100 * (1 / (P.β * P.N)) + 4 * (2^P.J / P.B) := by unfold τ; ring
  have small : F.q w ≤ P.τ ∧ F.r w ≤ P.τ := by
    by_cases s : 0 ≤ w.u
    · have p1 : Model.p w ≤ exp (-w.y) := (wt_le_exp _).trans (exp_le_exp.mpr (by linarith))
      have move : F.next w = ⟨w.u + P.B * (Model.p w - F.q w - θ * F.r w),
        (F.next w).y, (F.next w).W⟩ := rfl
      have mu : (F.next w).u = w.u + P.B * (Model.p w - F.q w - θ * F.r w) := rfl
      rw [mu] at hu'
      have lo := (abs_le.mp hu').1
      have hi' := (abs_le.mp hu).2
      have sum : F.q w + θ * F.r w ≤ Model.p w + 2 * (2^P.J / P.B) := by
        rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ b]
        linarith
      constructor <;> nlinarith [h.1, h.2]
    · push Not at s
      have q1 : F.q w ≤ exp (-w.y) := (wt_le_exp _).trans (exp_le_exp.mpr (by
        nlinarith [F.shape.a_mem.1]))
      have r1 : F.r w ≤ exp (-w.y) := (wt_le_exp _).trans (exp_le_exp.mpr (by
        nlinarith [F.shape.b_mem.1, F.shape.θ_mem.1]))
      constructor <;> linarith
  have m := mul_pos F.M_pos β0
  have kr : F.k * F.r w ≤ 235/100 * P.τ :=
    mul_le_mul F.k_mem.2 small.2 r0.le (by norm_num)
  have kr0 := mul_pos (by linarith [F.k_mem.1] : 0 < F.k) r0
  have t0 := P.τ_pos
  refine ⟨H.lift.next, ?_, ?_, ?_⟩
  · have step : |(F.next w).y - w.y| ≤ 3 * P.β * P.τ := by
      rw [show (F.next w).y - w.y = P.β * (F.q w - F.k * F.r w) by
        change w.y + P.β * (F.q w - F.k * F.r w) - w.y = _; ring, abs_mul, abs_of_pos β0]
      have : |F.q w - F.k * F.r w| ≤ 3 * P.τ := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have tri := abs_sub_le (F.next w).y w.y v.y
    push_cast
    linarith [H.y_near]
  · refine H.W_ge.trans ?_
    change w.W ≤ w.W + F.M * P.β * F.r w
    linarith [mul_pos m r0]
  · change w.W + P.M θ * P.β * F.r w ≤ _
    have mm : 0 < P.M θ * P.β := m
    push_cast
    nlinarith [H.W_le, mul_le_mul_of_nonneg_left small.2 mm.le]

end near

lemma Stage.widen {t n : ℕ} {l r : ℝ} (S : Stage P t n P.N l r) {i : ℕ} (hi : i ≤ P.J) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧
      Crossing (fun θ => (P.orb (t + i) θ).u) l' r' (-2^i) (2^i) ∧
      (∀ θ, ∀ h : θ ∈ Range, θ ∈ Icc l' r' → P.Near h i (P.orb t θ) (P.orb (t + i) θ)) ∧
      ∀ θ ∈ Icc l' r', ∀ k < t + i, P.Alive (P.orb k θ) := by
  have room := P.top_room
  have flat := P.flat
  have b := P.B_pos
  induction i with
  | zero =>
    refine ⟨l, r, subset_rfl, by simpa using S.cross, fun θ h m => ?_, S.past⟩
    exact ⟨(S.good θ h m).calm.lift, by simp, le_rfl, by simp⟩
  | succ i ih =>
    obtain ⟨l₁, r₁, s₁, C, H, A⟩ := ih (by omega)
    have two : (2:ℝ)^(i+1) = 2 * 2^i := by ring
    have le : (2:ℝ)^(i+1) ≤ 2^P.J := pow_le_pow_right₀ (by norm_num) hi
    have one : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    obtain ⟨l₂, r₂, s₂, C₂⟩ := cross_next (s₁.trans S.sub) one (by positivity) two.le
      (by linarith) C (fun θ h m => by
        have G := S.good θ h (s₁ m)
        have D4 := (H θ h m).D_ge G (by omega)
        have D0 : 0 ≤ (P.model h).D (P.orb (t + i) θ) := by linarith
        exact ⟨D0, (H θ h m).lift.mate D0, by linarith [((H θ h m).top_le G (by omega)).2]⟩)
    refine ⟨l₂, r₂, s₂.trans s₁, C₂, fun θ h m => ?_, fun θ m k hk => ?_⟩
    · have u1 := (abs_of_cross C (s₂ m)).trans (by linarith : (2:ℝ)^i ≤ 2^P.J)
      have u2 := (abs_of_cross C₂ m).trans le
      rw [orb_next h] at u2
      have := (H θ h (s₂ m)).next (S.good θ h (s₁ (s₂ m))) (by omega) u1 u2
      rwa [← orb_next] at this
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with q | rfl
      · exact A θ (s₂ m) k q
      · have hθ := S.sub (s₁ (s₂ m))
        exact alive_of_odds hθ ((H θ hθ (s₂ m)).top_le (S.good θ hθ (s₁ (s₂ m))) (by omega)).1

end LongTails.Proofs.SeparableLogisticPairRuns.Plan
