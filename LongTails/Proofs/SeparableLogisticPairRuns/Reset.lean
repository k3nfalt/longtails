import LongTails.Proofs.SeparableLogisticPairRuns.Step

namespace LongTails.Proofs.SeparableLogisticPairRuns.Model

open Real Set

variable {F : Model} {w : Scores}

structure Sharp (F : Model) : Prop where
  tail : exp (-(F.B / 10)) ≤ 1/10^6
  tilt : F.β ≤ F.B / 10^4
  lift : F.M * F.β ≤ F.B / 1000

lemma third_score : w.y + F.D w - F.b * w.u = w.W - (F.A - 1) * w.y - F.b * w.u := by
  unfold D; ring

lemma high {x e : ℝ} (h : e ≤ x) : wt x ≤ exp (-e) :=
  (wt_le_exp x).trans (exp_le_exp.mpr (by linarith))

lemma low {x e : ℝ} (h : x ≤ -e) : 1 - exp (-e) ≤ wt x := by
  have t := high (x := -x) (e := e) (by linarith)
  rw [← wt_compl] at t
  linarith

lemma left_weights (hu : w.u ≤ -(F.B / 5)) (hy : |w.y| ≤ F.B / 1000) (hW : 0 ≤ w.W) :
    1 - exp (-(F.B / 10)) ≤ p w ∧ F.q w ≤ exp (-(F.B / 10)) ∧ F.r w ≤ exp (-(F.B / 10)) := by
  obtain ⟨y0, y1⟩ := abs_le.mp hy
  have b := F.B_pos
  refine ⟨low (by linarith), high ?_, high ?_⟩
  · nlinarith [F.shape.a_mem.1]
  · rw [third_score]
    nlinarith [F.A_mem.1, F.A_mem.2, F.shape.b_mem.1, F.shape.θ_mem.1]

lemma right_weights (hu : 57/100 * F.B ≤ w.u) (hy : |w.y| ≤ F.B / 1000)
    (hW : w.W ≤ 26/100 * F.B) :
    p w ≤ exp (-(F.B / 10)) ∧ 1 - exp (-(F.B / 10)) ≤ F.q w ∧ 1 - exp (-(F.B / 10)) ≤ F.r w := by
  obtain ⟨y0, y1⟩ := abs_le.mp hy
  have b := F.B_pos
  refine ⟨high (by linarith), low ?_, low ?_⟩
  · nlinarith [F.shape.a_mem.1]
  · rw [third_score]
    nlinarith [F.A_mem.1, F.A_mem.2, F.shape.b_mem.1, F.shape.θ_mem.1]

lemma left_step (hu : w.u ≤ -(F.B / 5)) (hy : |w.y| ≤ F.B / 1000) (hW : 0 ≤ w.W) :
    let e := exp (-(F.B / 10))
    |(F.next w).u - (w.u + F.B)| ≤ 3 * e * F.B ∧ |(F.next w).y - w.y| ≤ 3 * e * F.β ∧
      w.W ≤ (F.next w).W ∧ (F.next w).W ≤ w.W + e * (F.M * F.β) := by
  intro e
  obtain ⟨p0, q1, r1⟩ := left_weights hu hy hW
  have p1 := (p_mem (w := w)).2
  have q0 := (F.q_mem (w := w)).1
  have r0 := (F.r_mem (w := w)).1
  have e0 : 0 < e := exp_pos _
  have θr : F.θ * F.r w ≤ e := by nlinarith [F.shape.θ_mem.1, F.shape.θ_mem.2]
  have θ0 := mul_pos (by linarith [F.shape.θ_mem.1] : 0 < F.θ) r0
  have kr : F.k * F.r w ≤ 3 * e := by nlinarith [F.k_mem.1, F.k_mem.2]
  have k0 := mul_pos (by linarith [F.k_mem.1] : 0 < F.k) r0
  have m := mul_pos F.M_pos F.β_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (F.next w).u - (w.u + F.B) = F.B * (p w - F.q w - F.θ * F.r w - 1) by
      unfold next; ring, abs_mul, abs_of_pos F.B_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) F.B_pos.le
  · rw [show (F.next w).y - w.y = F.β * (F.q w - F.k * F.r w) by unfold next; ring, abs_mul,
      abs_of_pos F.β_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) F.β_pos.le
  · change w.W ≤ w.W + F.M * F.β * F.r w
    linarith [mul_pos m r0]
  · change w.W + F.M * F.β * F.r w ≤ _
    nlinarith [mul_le_mul_of_nonneg_left r1 m.le]

lemma right_step (hu : 57/100 * F.B ≤ w.u) (hy : |w.y| ≤ F.B / 1000)
    (hW : w.W ≤ 26/100 * F.B) :
    let e := exp (-(F.B / 10))
    |(F.next w).u - (w.u - F.B * (1 + F.θ))| ≤ 3 * e * F.B ∧
      |(F.next w).y - (w.y + F.β * (1 - F.k))| ≤ 3 * e * F.β ∧
      w.W + (1 - e) * (F.M * F.β) ≤ (F.next w).W ∧ (F.next w).W ≤ w.W + F.M * F.β := by
  intro e
  obtain ⟨p1, q0, r0⟩ := right_weights hu hy hW
  have p0 := (p_mem (w := w)).1
  have q1 := (F.q_mem (w := w)).2
  have r1 := (F.r_mem (w := w)).2
  have e0 : 0 < e := exp_pos _
  have θr : F.θ * (1 - F.r w) ≤ e := by nlinarith [F.shape.θ_mem.1, F.shape.θ_mem.2]
  have θ0 := mul_pos (by linarith [F.shape.θ_mem.1] : 0 < F.θ) (sub_pos.mpr r1)
  have kr : F.k * (1 - F.r w) ≤ 3 * e := by nlinarith [F.k_mem.1, F.k_mem.2]
  have k0 := mul_pos (by linarith [F.k_mem.1] : 0 < F.k) (sub_pos.mpr r1)
  have m := mul_pos F.M_pos F.β_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (F.next w).u - (w.u - F.B * (1 + F.θ)) =
      F.B * (p w + (1 - F.q w) + F.θ * (1 - F.r w)) by unfold next; ring, abs_mul,
      abs_of_pos F.B_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) F.B_pos.le
  · rw [show (F.next w).y - (w.y + F.β * (1 - F.k)) =
      F.β * (F.k * (1 - F.r w) - (1 - F.q w)) by unfold next; ring, abs_mul,
      abs_of_pos F.β_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) F.β_pos.le
  · change _ ≤ w.W + F.M * F.β * F.r w
    nlinarith [mul_le_mul_of_nonneg_left r0 m.le]
  · change w.W + F.M * F.β * F.r w ≤ _
    nlinarith [mul_le_mul_of_nonneg_left r1.le m.le]

lemma reset (S : F.Sharp) {ρ : ℝ} (hρ : ρ ∈ Icc (25/100 : ℝ) (42/100))
    (hu : |w.u + ρ * F.B| ≤ F.B / 1000) (hy : |w.y| ≤ F.B / 2000)
    (W0 : 0 ≤ w.W) (W1 : w.W ≤ 25/100 * F.B) :
    let e := exp (-(F.B / 10))
    let w' := F.next (F.next (F.next w))
    |w'.u - (w.u + F.B * (1 - F.θ))| ≤ 9 * e * F.B ∧
      |w'.y - (w.y + F.β * (1 - F.k))| ≤ 9 * e * F.β ∧
      w.W + (1 - e) * (F.M * F.β) ≤ w'.W ∧ w'.W ≤ w.W + (1 + 2 * e) * (F.M * F.β) ∧
      1/2 ≤ p w ∧ 1/2 ≤ F.q (F.next w) ∧ 1/2 ≤ p (F.next (F.next w)) := by
  intro e w'
  have b := F.B_pos
  have e1 : e ≤ 1/10^6 := S.tail
  have e0 : 0 < e := exp_pos _
  have β0 := F.β_pos
  have m := mul_pos F.M_pos β0
  have eB : e * F.B ≤ F.B / 10^6 := by nlinarith
  have eβ : e * F.β ≤ F.B / 10^10 := by nlinarith [S.tilt]
  have eM : e * (F.M * F.β) ≤ F.B / 10^9 := by nlinarith [S.lift]
  have kb : -(2 * F.β) ≤ F.β * (1 - F.k) ∧ F.β * (1 - F.k) ≤ 0 := by
    constructor <;> nlinarith [F.k_mem.1, F.k_mem.2]
  have θB : 65/100 * F.B ≤ F.B * F.θ ∧ F.B * F.θ ≤ 68/100 * F.B := by
    constructor <;> nlinarith [F.shape.θ_mem.1, F.shape.θ_mem.2]
  have ρB : 25/100 * F.B ≤ ρ * F.B ∧ ρ * F.B ≤ 42/100 * F.B := by
    constructor <;> nlinarith [hρ.1, hρ.2]
  obtain ⟨u0, u1⟩ := abs_le.mp hu
  obtain ⟨y0, y1⟩ := abs_le.mp hy
  have first := left_step (F := F) (w := w) (by linarith) (by linarith [hy]) W0
  have a1 := (left_weights (F := F) (w := w) (by linarith) (by linarith [hy]) W0).1
  obtain ⟨A1, B1, C1, D1⟩ := first
  obtain ⟨A1l, A1r⟩ := abs_le.mp A1
  obtain ⟨B1l, B1r⟩ := abs_le.mp B1
  have hy2 : |(F.next w).y| ≤ F.B / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu2 : 57/100 * F.B ≤ (F.next w).u := by linarith
  have hW2 : (F.next w).W ≤ 26/100 * F.B := by linarith
  obtain ⟨A2, B2, C2, D2⟩ := right_step hu2 hy2 hW2
  have a2 := (right_weights hu2 hy2 hW2).2.1
  obtain ⟨A2l, A2r⟩ := abs_le.mp A2
  obtain ⟨B2l, B2r⟩ := abs_le.mp B2
  have tilt := S.tilt
  have hy3 : |(F.next (F.next w)).y| ≤ F.B / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu3 : (F.next (F.next w)).u ≤ -(F.B / 5) := by linarith
  have hW3 : 0 ≤ (F.next (F.next w)).W := by nlinarith
  obtain ⟨A3, B3, C3, D3⟩ := left_step hu3 hy3 hW3
  have a3 := (left_weights hu3 hy3 hW3).1
  obtain ⟨A3l, A3r⟩ := abs_le.mp A3
  obtain ⟨B3l, B3r⟩ := abs_le.mp B3
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (dsimp only [w']; linarith) | linarith

end LongTails.Proofs.SeparableLogisticPairRuns.Model
