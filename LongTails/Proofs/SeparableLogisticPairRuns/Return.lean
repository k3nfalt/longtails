import LongTails.Proofs.SeparableLogisticPairRuns.Widen

namespace LongTails.Proofs.SeparableLogisticPairRuns.Plan

open Real Set

variable {P : Plan}

lemma logit_window {x : ℝ} (hx : wt x ∈ Icc (27/100 : ℝ) (40/100)) : x ∈ Icc (0 : ℝ) 1 := by
  have e := exp_pos x
  have a := (le_div_iff₀ (by positivity)).mp hx.1
  have b := (div_le_iff₀ (by positivity)).mp hx.2
  constructor
  · by_contra! bad
    linarith [exp_le_one_iff.mpr bad.le]
  · by_contra! bad
    linarith [exp_le_exp.mpr bad.le, exp_one_gt_d9]

lemma B_large : 10^32 ≤ P.B := by linarith [P.top_room, P.top_large]

lemma weights_at_return {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {v w : Scores}
    (G : P.Good h n P.N v) (H : P.Near h P.J v w)
    (hq : (P.model h).q w ∈ Icc (27/100 : ℝ) (40/100)) :
    Model.p w ≤ 1/10^6 ∧ (P.model h).r w ≤ 1/10^6 := by
  set F := P.model h
  have o := H.odds G le_rfl
  have D4 : 4 ≤ F.D w := H.D_ge G le_rfl
  have bN := P.N_pos
  have tiny : exp (-w.y) ≤ 1/10^28 := by
    refine o.trans ?_
    rw [div_le_div_iff₀ bN (by norm_num)]
    linarith [P.N_large]
  have y60 : 60 ≤ w.y := by
    by_contra! bad
    have e : exp (60 : ℝ) ≤ 2.7182818286 ^ 60 := by
      rw [show exp (60:ℝ) = exp 1 ^ 60 by rw [← exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 60
    have f : exp (-60 : ℝ) ≤ 1/10^28 := (exp_le_exp.mpr (by linarith)).trans tiny
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)] at f
    have g := f.trans e
    norm_num at g
  obtain ⟨x0, x1⟩ := logit_window hq
  change 0 ≤ w.y - F.a * w.u at x0
  change w.y - F.a * w.u ≤ 1 at x1
  have a0 := F.shape.a_mem.1
  have a1 := F.shape.a_mem.2
  have u0 : 0 ≤ w.u := by
    by_contra! bad
    nlinarith
  have u1 : 99/100 * w.u ≤ w.y := by nlinarith
  have bu : F.b * w.u ≤ 69/100 * w.u := mul_le_mul_of_nonneg_right F.shape.b_mem.2 u0
  constructor
  · exact ((wt_le_exp _).trans (exp_le_exp.mpr (by linarith))).trans (tiny.trans (by norm_num))
  · have arg : 18 ≤ w.y + F.D w - F.b * w.u := by linarith
    refine (wt_le_exp _).trans ((exp_le_exp.mpr (neg_le_neg arg)).trans ?_)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have e : (2.7182818283 : ℝ) ^ 18 ≤ exp 18 := by
      rw [show exp (18:ℝ) = exp 1 ^ 18 by rw [← exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 18
    exact le_trans (by norm_num) e

lemma height {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {v : Scores} (G : P.Good h n P.N v)
    (hn : n ≤ P.L) : v.W + 2 * (P.M θ * P.β) ≤ P.B / 5 := by
  have ylog : v.y ≤ log P.top := (le_log_iff_exp_le (by linarith [P.top_large])).mpr
    (G.top_le (run_top le_rfl)).1
  have M0 := P.M_mem h
  have M1 : 0 < P.M θ := (div_pos (by norm_num) P.ε_pos).trans_le M0.1
  have c : (n:ℝ) ≤ P.L := Nat.cast_le.mpr hn
  have pot := G.pot
  change v.W - 4/100 * P.M θ * v.y ≤ _ at pot
  have b := P.β_pos
  have l0 : 0 ≤ log P.top := log_nonneg (by linarith [P.top_large])
  have r : 41 / P.ε * (2 * P.β * (P.L + 3) + 4/100 * log P.top) + 10^5 ≤ P.B / 5 := P.runs
  have cost : P.M θ * (2 * P.β * (P.L + 3) + 4/100 * log P.top) ≤ P.B / 5 - 10^5 :=
    (mul_le_mul_of_nonneg_right M0.2 (by positivity)).trans (by linarith)
  have m := mul_pos M1 b
  nlinarith [mul_le_mul_of_nonneg_left ylog M1.le, mul_le_mul_of_nonneg_left c m.le]

lemma log_top_le : 2 * (log P.top + 2) ≤ 2^P.J := P.wide

lemma first_update {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {v w : Scores}
    (G : P.Good h n P.N v) (H : P.Near h P.J v w) (hu : |w.u| ≤ 2^P.J)
    (hq : (P.model h).q w ∈ Icc (27/100 : ℝ) (40/100)) :
    let F := P.model h
    let z := F.next w
    |z.u + F.q w * P.B| ≤ P.B / 2000 ∧ |z.y| ≤ P.B / 2000 ∧
      |z.y - (v.y + P.β * F.q w)| ≤ P.β / 5000 ∧ v.W ≤ z.W ∧
      z.W ≤ v.W + 1/10 * (P.M θ * P.β) := by
  intro F z
  have b := P.B_pos
  have β0 := P.β_pos
  have big := P.B_large
  obtain ⟨p1, r1⟩ := weights_at_return G H hq
  have p0 := (Model.p_mem (w := w)).1
  have r0 := (F.r_mem (w := w)).1
  have near := H.small le_rfl
  obtain ⟨n1, n2⟩ := abs_le.mp near.1
  have flat := P.flat
  have ylog : |v.y| ≤ log P.top := (le_log_iff_exp_le (by linarith [P.top_large])).mpr
    (G.top_le (run_top le_rfl)).2
  obtain ⟨v0, v1⟩ := abs_le.mp ylog
  have wide := P.log_top_le
  have m : 0 < P.M θ * P.β := mul_pos F.M_pos β0
  have tilt : P.β ≤ P.B / 10^4 := (sharp (P := P) h).tilt
  obtain ⟨q0, q1⟩ := hq
  obtain ⟨u0, u1⟩ := abs_le.mp hu
  have kr : F.k * F.r w ≤ 3/10^6 := by
    have := mul_le_mul F.k_mem.2 r1 r0.le (by norm_num)
    linarith
  have kr0 := mul_pos (by linarith [F.k_mem.1] : 0 < F.k) r0
  have θr : θ * F.r w ≤ 1/10^6 := by
    have := mul_le_mul h.2 r1 r0.le (by norm_num)
    linarith
  have θr0 := mul_pos (by linarith [h.1] : 0 < θ) r0
  have zu : z.u + F.q w * P.B = w.u + P.B * (Model.p w - θ * F.r w) := by
    change w.u + P.B * (Model.p w - F.q w - θ * F.r w) + _ = _; ring
  have zy : z.y = w.y + P.β * F.q w - P.β * (F.k * F.r w) := by
    change w.y + P.β * (F.q w - F.k * F.r w) = _; ring
  have zW : z.W = w.W + P.M θ * P.β * F.r w := rfl
  have c1 : P.B * (Model.p w - θ * F.r w) ≤ P.B * (1/10^6) :=
    mul_le_mul_of_nonneg_left (by linarith) b.le
  have c2 : P.B * (-(1/10^6)) ≤ P.B * (Model.p w - θ * F.r w) :=
    mul_le_mul_of_nonneg_left (by linarith) b.le
  have d1 : P.β * F.q w ≤ P.β * (40/100) := mul_le_mul_of_nonneg_left q1 β0.le
  have d0 : 0 ≤ P.β * F.q w := mul_nonneg β0.le (by linarith)
  have d2 : P.β * (F.k * F.r w) ≤ P.β * (3/10^6) := mul_le_mul_of_nonneg_left kr β0.le
  have d3 := mul_pos β0 kr0
  have g1 := mul_le_mul_of_nonneg_left near.2.2 m.le
  have g2 := mul_le_mul_of_nonneg_left r1 m.le
  have g3 := mul_pos m r0
  have W1 := H.W_le
  have W0 := H.W_ge
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zu, abs_le]; constructor <;> linarith
  · rw [zy, abs_le]; constructor <;> linarith
  · rw [zy, abs_le]; constructor <;> linarith
  · rw [zW]; linarith
  · rw [zW]; linarith

lemma level_le : P.level ≤ 1/4 := by
  unfold level
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [P.top_large])

lemma return_moves {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {v w : Scores}
    (G : P.Good h n P.N v) (H : P.Near h P.J v w) (hn : n ≤ P.L) (hu : |w.u| ≤ 2^P.J)
    (hq : (P.model h).q w ∈ Icc (27/100 : ℝ) (40/100)) :
    let F := P.model h
    let w' := F.next (F.next (F.next (F.next w)))
    |w'.u - P.B * (1 - θ - F.q w)| ≤ P.B / 1000 ∧
      v.y - 11/10 * P.β ≤ w'.y ∧ w'.y ≤ v.y - 9/10 * P.β ∧
      v.W + 9/10 * (P.M θ * P.β) ≤ w'.W ∧ w'.W ≤ v.W + 12/10 * (P.M θ * P.β) ∧
      P.Alive w ∧ P.Alive (F.next w) ∧ P.Alive (F.next (F.next w)) ∧
      P.Alive (F.next (F.next (F.next w))) := by
  intro F w'
  have β0 := P.β_pos
  have b := P.B_pos
  have S := sharp (P := P) h
  obtain ⟨zu, zy, zv, z0, z1⟩ := first_update G H hu hq
  have tall := height G hn
  have m : 0 < P.M θ * P.β := mul_pos F.M_pos β0
  have hzu : |(F.next w).u + F.q w * F.B| ≤ F.B / 1000 :=
    zu.trans (show P.B / 2000 ≤ P.B / 1000 by linarith)
  have lift := H.lift.next.W_nonneg
  have R := F.reset S ⟨by linarith [hq.1], by linarith [hq.2]⟩ hzu zy lift
    (show _ ≤ 25/100 * P.B by linarith)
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
  obtain ⟨Cl, Cr⟩ := abs_le.mp zu
  obtain ⟨Dl, Dr⟩ := abs_le.mp zv
  have Fθ : F.B * (1 - F.θ) = P.B - P.B * θ := by change P.B * (1 - θ) = _; ring
  have Fk : F.β * (1 - F.k) = P.β * θ - 2 * P.β := by
    change P.β * (1 - (3 - θ)) = _; ring
  rw [Fθ] at Al Ar
  rw [Fk] at Bl Br
  have t1 := mul_le_mul_of_nonneg_left h.1 β0.le
  have t2 := mul_le_mul_of_nonneg_left h.2 β0.le
  have t3 := mul_le_mul_of_nonneg_left hq.1 β0.le
  have t4 := mul_le_mul_of_nonneg_left hq.2 β0.le
  have Wl' : (F.next w).W + (1 - e) * (P.M θ * P.β) ≤ w'.W := Wl
  have Wu' : w'.W ≤ (F.next w).W + (1 + 2 * e) * (P.M θ * P.β) := Wu
  have lev := P.level_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact Or.inr (show P.level ≤ F.q w by linarith [hq.1])
  · exact Or.inl (show P.level ≤ Model.p _ by linarith)
  · exact Or.inr (show P.level ≤ F.q _ by linarith)
  · exact Or.inl (show P.level ≤ Model.p _ by linarith)

lemma Good.y_large {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {v : Scores} (G : P.Good h n P.N v) :
    1 + 11/10 * P.β ≤ v.y := by
  have m := P.mild_β
  have n := P.N_pos
  have t := G.odds_end
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div] at t
  rw [← exp_le_exp]
  refine le_trans ?_ t
  have s : exp (1 + 11/10 * P.β) ≤ 3 * exp (3 * P.β) := by
    rw [exp_add]
    exact mul_le_mul exp_one_lt_three.le (exp_le_exp.mpr (by linarith [P.β_pos]))
      (exp_pos _).le (by norm_num)
  linarith [exp_pos (3 * P.β)]

lemma Rise.renew {θ : ℝ} {h : θ ∈ Range} {n : ℕ} {v w : Scores} (G : P.Good h n P.N v)
    (lift : (P.model h).Lift w)
    (y0 : v.y - 11/10 * P.β ≤ w.y) (y1 : w.y ≤ v.y - 9/10 * P.β)
    (W0 : v.W + 9/10 * (P.M θ * P.β) ≤ w.W) (W1 : w.W ≤ v.W + 12/10 * (P.M θ * P.β)) :
    P.Good h (n + 1) 0 w := by
  have β0 := P.β_pos
  have M0 : 0 < P.M θ := (P.model h).M_pos
  have m : 0 < P.M θ * P.β := mul_pos M0 β0
  have v1 := G.y_large
  have v0 : 0 ≤ v.y := by linarith
  refine ⟨⟨lift, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have g := G.calm.D_ge
    change 5 ≤ w.W - (7 - θ) * w.y
    change 5 ≤ v.W - (7 - θ) * v.y at g
    have := mul_le_mul_of_nonneg_left (y1.trans (by linarith : _ ≤ v.y))
      (by linarith [h.2] : 0 ≤ 7 - θ)
    linarith
  · exact G.calm.W_ge.trans (by linarith)
  · linarith
  · have g := G.grow
    rw [P.floor_spec.1] at g
    have E := exp_pos (11/10 * P.β)
    have e2 := add_one_le_exp (11/10 * P.β)
    have u : exp v.y ≤ exp w.y * exp (11/10 * P.β) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have y : v.y ≤ (v.y - 11/10 * P.β) * exp (11/10 * P.β) := by
      nlinarith [mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ v.y - 11/10 * P.β),
        mul_nonneg β0.le (by linarith : 0 ≤ v.y - 11/10 * P.β - 1)]
    have z := mul_le_mul_of_nonneg_right y0 E.le
    have := le_of_mul_le_mul_right (by linarith :
      P.floor * exp (11/10 * P.β) ≤ (exp w.y + w.y) * exp (11/10 * P.β)) E
    simpa using this
  · have g := G.cap
    have N0 := P.N_pos
    have s : exp w.y * (1 + 9/10 * P.β) ≤ exp v.y := by
      calc
        _ ≤ exp w.y * exp (9/10 * P.β) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (9/10 * P.β)]) (exp_pos _).le
        _ = exp (w.y + 9/10 * P.β) := (exp_add _ _).symm
        _ ≤ _ := exp_le_exp.mpr (by linarith)
    have c : 100 * (1 + P.β) * P.N + 4 * P.β * P.N ≤
        100 * (1 + P.β) * P.N * (1 + 9/10 * P.β) := by
      nlinarith [mul_pos β0 N0, mul_pos (mul_pos β0 β0) N0]
    have := le_of_mul_le_mul_right (s.trans (g.trans c)) (by linarith)
    simpa using this
  · have g := G.pot
    change w.W - 4/100 * P.M θ * w.y ≤ _
    change v.W - 4/100 * P.M θ * v.y ≤ _ at g
    have y := mul_le_mul_of_nonneg_left y0 (by positivity : 0 ≤ 4/100 * P.M θ)
    push_cast
    linarith

end LongTails.Proofs.SeparableLogisticPairRuns.Plan
