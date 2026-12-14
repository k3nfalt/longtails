import LongTails.Proofs.SeparableLogisticPairRuns.Reset
import LongTails.Proofs.SeparableLogisticPairRuns.Crossing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

namespace Model

variable {F : Model} {w : Scores}

lemma Calm.odds_lower (h : F.Calm w) (hu : |w.u| ≤ 1) :
    exp w.y + w.y + 2/10 * F.β ≤ exp (F.next w).y + (F.next w).y := by
  have s := (h.y_step hu).1
  have b := F.β_pos
  have U := exp_pos w.y
  have q0 : 1 / (1 + 272/100 * exp w.y) ≤ F.q w := by
    apply one_div_le_one_div_of_le (by positivity)
    have au : -(F.a * w.u) ≤ 1 := by
      nlinarith [F.shape.a_mem.1, F.shape.a_mem.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
    have e : exp (w.y - F.a * w.u) ≤ exp w.y * exp 1 := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    nlinarith [exp_one_lt_d9]
  have dy : 0 ≤ (F.next w).y - w.y := by linarith [mul_pos b (F.q_mem (w := w)).1]
  have g : exp w.y * (1 + ((F.next w).y - w.y)) ≤ exp (F.next w).y := by
    have t := add_one_le_exp ((F.next w).y - w.y)
    calc
      _ ≤ exp w.y * exp ((F.next w).y - w.y) := mul_le_mul_of_nonneg_left (by linarith) U.le
      _ = _ := by rw [← exp_add]; ring_nf
  have part : 25/100 ≤ 8/10 * F.q w * (1 + exp w.y) := by
    have q1 := (div_le_iff₀ (by positivity)).mp q0
    nlinarith [(F.q_mem (w := w)).1]
  nlinarith [mul_le_mul_of_nonneg_left part b.le,
    mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ 1 + exp w.y)]

lemma Calm.odds_upper (h : F.Calm w) (hu : |w.u| ≤ 1) {C : ℝ}
    (hC : 100 * (1 + F.β) * exp F.β ≤ C) (cap : exp w.y ≤ C) :
    exp (F.next w).y ≤ C + 4 * F.β ∧
      exp (F.next w).y ≤ max C (exp w.y + 4 * F.β) := by
  have b := F.β_pos
  have U := exp_pos w.y
  have s := (h.y_step hu).2
  have q1 := (F.q_mem (w := w)).2
  have key : exp (F.next w).y ≤ max C (exp w.y + 4 * F.β) := by
    by_cases small : exp w.y ≤ 100 * (1 + F.β)
    · apply le_max_of_le_left
      refine le_trans ?_ hC
      calc
        _ ≤ exp (w.y + F.β) := exp_le_exp.mpr (by nlinarith)
        _ = exp w.y * exp F.β := exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right small (exp_pos _).le
    · apply le_max_of_le_right
      push Not at small
      have qU : F.q w * exp w.y ≤ 272/100 := by
        have au : F.a * w.u ≤ 1 := by
          nlinarith [F.shape.a_mem.1, F.shape.a_mem.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
        have t := mul_le_mul_of_nonneg_right (wt_le_exp (w.y - F.a * w.u)) U.le
        rw [← exp_add] at t
        have r : exp (-(w.y - F.a * w.u) + w.y) ≤ exp 1 := exp_le_exp.mpr (by linarith)
        change F.q w * exp w.y ≤ _ at t
        linarith [exp_one_lt_d9]
      set x := F.β * F.q w with hx
      have x0 : 0 ≤ x := (mul_pos b (F.q_mem (w := w)).1).le
      have xU : x * exp w.y ≤ 272/100 * F.β := by
        rw [hx]; nlinarith [mul_le_mul_of_nonneg_left qU b.le]
      have x1 : x ≤ 1/10 := by
        by_contra! bad
        nlinarith
      have e : exp x ≤ 1 + x + x^2 := by
        have t := abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg x0]; linarith : |x| ≤ 1)
        linarith [(abs_le.mp t).2]
      calc
        _ ≤ exp (w.y + x) := exp_le_exp.mpr (by linarith)
        _ = exp w.y * exp x := exp_add _ _
        _ ≤ exp w.y * (1 + x + x^2) := mul_le_mul_of_nonneg_left e U.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left x1 (mul_nonneg x0 U.le)]
  exact ⟨key.trans (max_le (by linarith) (by linarith)), key⟩

lemma expand {d : ℝ} (hd : 1 ≤ d) (dB : 80 * d ≤ F.B) (D0 : 0 ≤ F.D w)
    (Dy : 0 ≤ F.D w + 2 * w.y) (room : 80 * exp |w.y| ≤ F.B) :
    (w.u = d → (F.next w).u ≤ -(2 * d)) ∧ (w.u = -d → 2 * d ≤ (F.next w).u) := by
  have b := F.B_pos
  have m1 : 75 * d / F.B ≤ 1 := (div_le_one b).mpr (by linarith)
  have hm : 75 * d / F.B * exp |w.y| ≤ exp (F.a * d) := by
    have grow : 99/100 * d ≤ exp (F.a * d) := by
      have t := add_one_le_exp (F.a * d)
      nlinarith [F.shape.a_mem.1]
    rw [div_mul_eq_mul_div, div_le_iff₀ b]
    nlinarith [mul_le_mul_of_nonneg_left room (by linarith : 0 ≤ d),
      mul_le_mul_of_nonneg_right grow b.le]
  have m0 : 0 ≤ 75 * d / F.B := by positivity
  have e : F.B * (75 * d / F.B / 25) = 3 * d := by field_simp; norm_num
  constructor <;> intro hu
  · have t := inward_right (y := w.y) (D := F.D w) F.shape hd m0 m1 hm
    have s := mul_le_mul_of_nonneg_left t b.le
    change w.u + F.B * (wt (w.y + w.u) - wt (w.y - F.a * w.u) -
      F.θ * wt (w.y + F.D w - F.b * w.u)) ≤ _
    rw [hu]
    linarith
  · have t := inward_left (y := w.y) (D := F.D w) F.shape hd m0 m1 hm D0 Dy
    have s := mul_le_mul_of_nonneg_left t b.le
    change _ ≤ w.u + F.B * (wt (w.y + w.u) - wt (w.y - F.a * w.u) -
      F.θ * wt (w.y + F.D w - F.b * w.u))
    rw [hu, ← sub_eq_add_neg, show w.y - F.a * -d = w.y + F.a * d by ring,
      show w.y + F.D w - F.b * -d = w.y + F.D w + F.b * d by ring]
    linarith

lemma pair_alive : wt w.y ≤ p w ∨ wt w.y ≤ F.q w := by
  by_cases h : w.u ≤ 0
  · exact Or.inl (wt_anti (by linarith))
  · exact Or.inr (wt_anti (by nlinarith [F.shape.a_mem.1]))

end Model

end LongTails.Proofs.SeparableLogisticPairRuns
