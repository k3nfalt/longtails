import LongTails.Proofs.SeparableLogisticPairRuns.Run

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

namespace Medium

variable {F : Plan} {a : ℝ} {w : State} {j : ℕ}

lemma above {x : ℝ} (h : w.mean a ≤ x) : wt (F.B*x) ≤ 1/F.U a w := by
  apply (wt_le_exp _).trans
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (F.U0 a w) (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h F.B0.le))

lemma gap_weight (G : Medium F) {x t k : ℝ} (e : x + k*t = w.mean a)
    (hk : 16/100 ≤ k) (t0 : 0 ≤ t) (small : t ≤ 2/1000) (U : F.U a w ≤ 3*F.M) :
    2*t ≤ wt (F.B*x)/100 := by
  have h : F.B*k*t*exp (F.B*x) ≤ F.U a w := by
    apply (mul_le_mul_of_nonneg_right
      (show F.B*k*t ≤ exp (F.B*k*t) by linarith only [add_one_le_exp (F.B*k*t)])
      (exp_pos (F.B*x)).le).trans
    rw [← exp_add, Plan.U, ← e]
    exact (congrArg exp (by ring)).le
  have b := h.trans (U.trans G.M_step)
  have m : t*exp (F.B*x) ≤ 1/10^4 := by
    apply le_of_mul_le_mul_left _ F.B0
    have n := mul_le_mul_of_nonneg_right hk
      (mul_nonneg (mul_nonneg F.B0.le t0) (exp_pos (F.B*x)).le)
    linarith only [b,n,F.B0]
  rw [wt, le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
  rw [le_div_iff₀ (by positivity)]
  linarith only [m,small]

lemma gap_change (F : Plan) (a : ℝ) (w : State) :
    (F.next a w).gap a - w.gap a = w.q F.B - (a+F.d/(1+a))*w.p F.B a -
      (a-2*(F.d/(1+a)))*w.r F.B a := by
  unfold State.gap State.mean
  rw [Plan.next_v,Plan.next_y]
  ring

lemma gap (G : Medium F) (ha : a ∈ Range) (W : |w.gap a| ≤ 2/1000) (U : F.U a w ≤ 3*F.M) :
    F.Φ a (F.next a w)-F.Φ a w ≤ 10*F.d/F.U a w := by
  have D : 0 ≤ F.d/(1+a) := div_nonneg F.d0.le (by linarith only [ha.1])
  have E : F.d/(1+a) ≤ F.d :=
    div_le_self F.d0.le (by linarith only [ha.1])
  have p : 0 ≤ w.p F.B a := (wt_pos _).le
  have q : 0 ≤ w.q F.B := (wt_pos _).le
  have r : 0 ≤ w.r F.B a := (wt_pos _).le
  have x := gap_change F a w
  have e : w.p F.B a-2*w.r F.B a - 10*(|(F.next a w).gap a|-|w.gap a|) ≤ 10*(1/F.U a w) := by
    rcases le_total 0 (w.gap a) with h | h
    · rw [abs_of_nonneg h] at W ⊢
      have t : 2*w.gap a ≤ w.p F.B a/100 := gap_weight G
        (by rw [w.x_eq ha]; ring : w.x a+a*w.gap a = w.mean a) ha.1 h W U
      have Q : w.q F.B ≤ 1/F.U a w := above (sub_nonneg.mp h)
      have xp := mul_le_mul_of_nonneg_right
        (show 15/100 ≤ a+F.d/(1+a) by linarith only [ha.1,D]) p
      have xr := mul_le_mul_of_nonneg_right
        (show 0 ≤ a-2*(F.d/(1+a)) by linarith only [ha.1,E,F.thin]) r
      linarith only [xp,xr,t,Q,x,neg_le_abs ((F.next a w).gap a),p,r]
    · rw [abs_of_nonpos h] at W ⊢
      have t : 2*(-w.gap a) ≤ w.q F.B/100 :=
        gap_weight G (by unfold State.gap; ring : w.v+1*(-w.gap a) = w.mean a)
          (by norm_num) (neg_nonneg.mpr h) W U
      have P : w.p F.B a ≤ 1/F.U a w := above (by
        rw [w.x_eq ha]
        linarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith only [ha.1] : 0 ≤ a) h])
      have xp := mul_le_mul_of_nonneg_right
        (show a+F.d/(1+a) ≤ 2/10 by linarith only [ha.2,E,F.thin]) p
      have xr := mul_le_mul_of_nonneg_right
        (show a-2*(F.d/(1+a)) ≤ 2/10 by linarith only [ha.2,D]) r
      linarith only [xp,xr,t,P,x,le_abs_self ((F.next a w).gap a),p,q]
  unfold Plan.Φ
  rw [Plan.next_y]
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [mul_le_mul_of_nonneg_left e F.d0.le]

end Medium

end LongTails.Proofs.SeparableLogisticPairRuns
