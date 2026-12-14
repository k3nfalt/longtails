import LongTails.Proofs.SeparableLogisticPairRuns.Scalar

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

structure Scores where
  u : ℝ
  y : ℝ
  W : ℝ

structure Model where
  B : ℝ
  β : ℝ
  M : ℝ
  a : ℝ
  b : ℝ
  θ : ℝ
  shape : Shape a b θ
  B_pos : 0 < B
  β_pos : 0 < β
  M_big : 10^5 ≤ M

namespace Model

variable (F : Model) (w : Scores)

def k : ℝ := 3 - F.θ
def A : ℝ := 7 - F.θ
def D : ℝ := w.W - F.A * w.y
noncomputable def p : ℝ := wt (w.y + w.u)
noncomputable def q : ℝ := wt (w.y - F.a * w.u)
noncomputable def r : ℝ := wt (w.y + F.D w - F.b * w.u)
noncomputable def next : Scores :=
  ⟨w.u + F.B * (p w - F.q w - F.θ * F.r w), w.y + F.β * (F.q w - F.k * F.r w),
    w.W + F.M * F.β * F.r w⟩
noncomputable def Ψ : ℝ := w.W - 4/100 * F.M * w.y

structure Lift : Prop where
  W_nonneg : 0 ≤ w.W
  floor : 0 ≤ w.y + F.k / F.M * w.W

variable {F w}

lemma k_mem : F.k ∈ Icc (232/100 : ℝ) (235/100) := by
  unfold k; constructor <;> linarith [F.shape.θ_mem.1, F.shape.θ_mem.2]

lemma A_mem : F.A ∈ Icc (632/100 : ℝ) (635/100) := by
  unfold A; constructor <;> linarith [F.shape.θ_mem.1, F.shape.θ_mem.2]

lemma q_mem : F.q w ∈ Ioo (0 : ℝ) 1 := ⟨wt_pos _, wt_lt_one _⟩
lemma r_mem : F.r w ∈ Ioo (0 : ℝ) 1 := ⟨wt_pos _, wt_lt_one _⟩
lemma p_mem : p w ∈ Ioo (0 : ℝ) 1 := ⟨wt_pos _, wt_lt_one _⟩

lemma M_pos : 0 < F.M := by linarith [F.M_big]

lemma Lift.next (h : F.Lift w) : F.Lift (F.next w) := by
  have m := F.M_pos
  have r0 := (F.r_mem (w := w)).1
  have q0 := (F.q_mem (w := w)).1
  constructor
  · have := mul_pos (mul_pos m F.β_pos) r0
    change 0 ≤ w.W + F.M * F.β * F.r w
    linarith [h.W_nonneg]
  · have e : (F.next w).y + F.k / F.M * (F.next w).W =
        w.y + F.k / F.M * w.W + F.β * F.q w := by
      change w.y + F.β * (F.q w - F.k * F.r w) + F.k / F.M * (w.W + F.M * F.β * F.r w) = _
      field_simp
      ring
    rw [e]
    linarith [h.floor, mul_pos F.β_pos q0]

lemma Lift.y_lower (h : F.Lift w) (hD : 0 ≤ F.D w) : -(1/100) * F.D w ≤ w.y := by
  have m := F.M_pos
  have f := mul_nonneg m.le h.floor
  have e : F.M * (w.y + F.k / F.M * w.W) = F.M * w.y + F.k * w.W := by field_simp
  rw [e] at f
  have d : w.W = F.D w + F.A * w.y := by unfold D; ring
  rw [d] at f
  by_contra! bad
  have yM := mul_lt_mul_of_pos_left bad m
  have DM := mul_le_mul_of_nonneg_right F.M_big hD
  have kD := mul_le_mul_of_nonneg_right F.k_mem.2 hD
  have kA := mul_nonneg (by linarith [F.k_mem.1] : 0 ≤ F.k) (by linarith [F.A_mem.1] : 0 ≤ F.A)
  have kAy := mul_nonpos_of_nonneg_of_nonpos kA (by linarith : w.y ≤ 0)
  linarith

lemma Lift.mate (h : F.Lift w) (hD : 0 ≤ F.D w) : 0 ≤ F.D w + 2 * w.y := by
  linarith [h.y_lower hD]

structure Calm (F : Model) (w : Scores) : Prop where
  lift : F.Lift w
  D_ge : 5 ≤ F.D w
  W_ge : F.M * F.β ≤ w.W

lemma Calm.r_le (h : F.Calm w) (hu : |w.u| ≤ 1) : F.r w ≤ 3/100 * F.q w :=
  ratio_upper F.shape hu h.D_ge (h.lift.y_lower (by linarith [h.D_ge]))

lemma D_next : F.D (F.next w) = F.D w + F.β * ((F.M + F.k * F.A) * F.r w - F.A * F.q w) := by
  unfold D next
  ring

lemma Calm.next (h : F.Calm w) (hu : |w.u| ≤ 1) : F.Calm (F.next w) := by
  have m := F.M_pos
  have r0 := (F.r_mem (w := w)).1
  have q0 := (F.q_mem (w := w)).1
  have q1 := (F.q_mem (w := w)).2
  have b := F.β_pos
  have W' : w.W ≤ (F.next w).W := by
    change w.W ≤ w.W + F.M * F.β * F.r w
    linarith [mul_pos (mul_pos m b) r0]
  refine ⟨h.lift.next, ?_, h.W_ge.trans W'⟩
  rw [D_next]
  have kA := mul_nonneg (by linarith [F.k_mem.1] : 0 ≤ F.k) (by linarith [F.A_mem.1] : 0 ≤ F.A)
  by_cases low : F.D w ≤ 6
  · have ratio : F.q w ≤ 1000 * F.r w := ratio_lower F.shape hu low
    have gain : 0 ≤ (F.M + F.k * F.A) * F.r w - F.A * F.q w := by
      nlinarith [F.M_big, F.A_mem.2, mul_nonneg kA r0.le]
    nlinarith [h.D_ge, mul_nonneg b.le gain]
  · obtain ⟨lo, hi⟩ := abs_le.mp hu
    have yq : w.y * F.q w ≤ 2 := by
      have e := mul_wt_le (w.y - F.a * w.u)
      change (w.y - F.a * w.u) * F.q w ≤ 1 at e
      have au : F.a * w.u ≤ 1 := by nlinarith [F.shape.a_mem.1, F.shape.a_mem.2]
      nlinarith
    have cost : F.M * (F.β * F.q w) ≤ F.D w + 2 * F.A := by
      have d : w.W = F.D w + F.A * w.y := by unfold D; ring
      have t := mul_le_mul_of_nonneg_right h.W_ge q0.le
      rw [d] at t
      nlinarith [F.A_mem.1, h.D_ge]
    have cut : F.A * (F.β * F.q w) ≤ F.D w - 5 := by
      have x := mul_pos b q0
      nlinarith [F.M_big, F.A_mem.1, F.A_mem.2, h.D_ge]
    nlinarith [mul_nonneg b.le (mul_nonneg kA r0.le), mul_nonneg b.le (mul_nonneg m.le r0.le)]

lemma Calm.y_step (h : F.Calm w) (hu : |w.u| ≤ 1) :
    8/10 * (F.β * F.q w) ≤ (F.next w).y - w.y ∧ (F.next w).y - w.y ≤ F.β * F.q w := by
  have r1 := h.r_le hu
  have r0 := (F.r_mem (w := w)).1
  have q0 := (F.q_mem (w := w)).1
  have e : (F.next w).y - w.y = F.β * (F.q w - F.k * F.r w) := by unfold Model.next; ring
  rw [e]
  have kr : F.k * F.r w ≤ 2/10 * F.q w := by nlinarith [F.k_mem.1, F.k_mem.2]
  have kr0 := mul_nonneg (by linarith [F.k_mem.1] : 0 ≤ F.k) r0.le
  constructor <;> nlinarith [F.β_pos]

lemma Calm.Ψ_step (h : F.Calm w) (hu : |w.u| ≤ 1) : F.Ψ (F.next w) ≤ F.Ψ w := by
  have r1 := h.r_le hu
  have s := (h.y_step hu).1
  have m := mul_pos F.M_pos F.β_pos
  have W' : (F.next w).W = w.W + F.M * F.β * F.r w := rfl
  unfold Ψ
  rw [W']
  nlinarith [mul_le_mul_of_nonneg_left r1 m.le, mul_le_mul_of_nonneg_left s F.M_pos.le,
    mul_pos m (F.q_mem (w := w)).1]

end Model
end LongTails.Proofs.SeparableLogisticPairRuns
