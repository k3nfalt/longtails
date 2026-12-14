import LongTails.Proofs.SeparableLogisticPairRuns.Repeat
import LongTails.Proofs.SeparableLogisticThreeRows

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution SeparableLogisticThreeRows

namespace Plan

variable (P : Plan)

noncomputable def frame (θ : ℝ) : Frame := ⟨P.δ, θ, 3 - θ, P.M θ * P.δ⟩

lemma orbit_eq (θ : ℝ) (t : ℕ) : let w := (P.frame θ).orbit P.B t
    P.B * w.lam = (P.orb t θ).u ∧ P.B * w.E = (P.orb t θ).y ∧ P.B * w.h = (P.orb t θ).W := by
  induction t with
  | zero => simp [Frame.orbit, orb]
  | succ t ih =>
    obtain ⟨hu, hy, hW⟩ := ih
    rw [Frame.orbit_succ, orb_succ]
    generalize (P.frame θ).orbit P.B t = w at *
    have first : P.B * (w.lam + w.E) = (P.orb t θ).y + (P.orb t θ).u := by
      rw [← hu, ← hy]; ring
    have second : P.B * (w.E - (P.frame θ).a * w.lam) =
        (P.orb t θ).y - (1 - P.δ) * (P.orb t θ).u := by
      rw [← hu, ← hy]; unfold Frame.a frame; ring
    have third : P.B * (w.h - (P.frame θ).b * w.lam -
        ((P.frame θ).θ + 2 * (P.frame θ).k) * w.E) = (P.orb t θ).y + ((P.orb t θ).W -
        (7 - θ) * (P.orb t θ).y) - (θ + (3 - θ) * P.δ) * (P.orb t θ).u := by
      rw [← hu, ← hy, ← hW]; unfold Frame.b frame; ring
    simp only [Frame.next, Frame.weight, Frame.score, raw, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, first, second, third, sigmoid_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hu]; unfold frame; ring
    · rw [← hy]; unfold frame β; ring
    · rw [← hW]; unfold frame β; ring

lemma misses {p : Params} (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ) {η : ℝ}
    (rate : 3 * P.B = η * p.R^2) (cond : (p.R / p.γ)^2 * P.δ = 2 + P.ε)
    (target : 3 * p.ε < P.level) :
    ∃ D : Instance p, ∀ t < P.L * P.N,
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  obtain ⟨θ, h, live⟩ := P.alive
  have d0 := P.δ_pos
  have d1 := P.δ_le
  have e0 := P.ε_pos
  have s0 : 0 < P.M θ * P.δ := mul_pos (P.model h).M_pos d0
  have s1 : P.M θ * P.δ ≤ 1/1000 := by
    have t := (mul_le_mul_of_nonneg_right (P.M_mem h).2 P.β_pos.le).trans P.tall
    have b := P.B_pos
    change P.M θ * (P.B * P.δ) ≤ _ at t
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad b]
  have V : (P.frame θ).Valid := by
    refine ⟨d0, by change P.δ ≤ 1; linarith, by change 0 ≤ θ; linarith [h.1],
      by change 0 ≤ 3 - θ; linarith [h.2], s0, ?_⟩
    change (θ + (3 - θ) * P.δ)^2 + (3 - θ)^2 * (1 - (1 - P.δ)^2) + P.M θ * P.δ ≤ 1
    have b1 : θ + (3 - θ) * P.δ ≤ 69/100 := (P.model h).shape.b_mem.2
    have b0 : 0 ≤ θ + (3 - θ) * P.δ := by nlinarith [h.1, h.2]
    have k2 : (3 - θ)^2 ≤ 6 := by nlinarith [h.1, h.2]
    have m2 : 1 - (1 - P.δ)^2 ≤ 2 * P.δ := by nlinarith
    have km := mul_le_mul k2 m2 (by nlinarith) (by norm_num)
    nlinarith
  obtain ⟨D, fail⟩ := Frame.misses V hn rp gp rate (by
    change 2 / P.δ + (1 + θ + 2 * (3 - θ))^2 / ((7 - θ)^2 / P.ε * P.δ) = _
    have A0 : 0 < 7 - θ := by linarith [h.2]
    have part : (7 - θ)^2 / ((7 - θ)^2 / P.ε * P.δ) = P.ε / P.δ := by field_simp
    rw [show 1 + θ + 2 * (3 - θ) = 7 - θ by ring, part, ← add_div, div_eq_iff d0.ne', cond])
  refine ⟨D, fun t ht => fail t fun j hj => ?_⟩
  obtain ⟨hu, hy, _⟩ := P.orbit_eq θ j
  rcases live j (by omega) with q | q
  · refine ⟨0, target.trans_le (q.trans_eq ?_)⟩
    change _ = Real.sigmoid (-(P.B * (_ + _)))
    rw [sigmoid_eq, ← hu, ← hy]
    congr 1
    ring
  · refine ⟨1, target.trans_le (q.trans_eq ?_)⟩
    change _ = Real.sigmoid (-(P.B * (_ - (1 - P.δ) * _)))
    rw [sigmoid_eq, ← hu, ← hy]
    congr 1
    ring

end Plan

end LongTails.Proofs.SeparableLogisticPairRuns
