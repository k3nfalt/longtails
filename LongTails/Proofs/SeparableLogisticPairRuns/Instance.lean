import LongTails.Proofs.SeparableLogisticPairRuns.Repeat
import LongTails.Proofs.SeparableLogisticRelay.RelayContactLoss

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set LogisticUniformCollision LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution

namespace Plan

variable (P : Plan)

noncomputable def frame (θ : ℝ) : Frame := ⟨P.δ, θ, 3 - θ, P.M θ * P.δ⟩

lemma sigmoid_eq (x : ℝ) : Real.sigmoid (-x) = wt x := by
  rw [Real.sigmoid_def, neg_neg, wt, one_div]

lemma orbit_eq (θ : ℝ) (t : ℕ) :
    P.B * (Replay.orbit P.B (P.frame θ) Physical.zero t).lam = (P.orb t θ).u ∧
      P.B * (Replay.orbit P.B (P.frame θ) Physical.zero t).E = (P.orb t θ).y ∧
      P.B * (Replay.orbit P.B (P.frame θ) Physical.zero t).h = (P.orb t θ).W := by
  induction t with
  | zero => simp [Replay.orbit, Physical.zero, orb]
  | succ t ih =>
    obtain ⟨hu, hy, hW⟩ := ih
    have step : Replay.orbit P.B (P.frame θ) Physical.zero (t + 1) =
        Replay.realStep P.B (P.frame θ) (Replay.orbit P.B (P.frame θ) Physical.zero t) :=
      Function.iterate_succ_apply' _ _ _
    rw [step, orb_succ]
    generalize Replay.orbit P.B (P.frame θ) Physical.zero t = w at *
    have first : P.B * w.first = (P.orb t θ).y + (P.orb t θ).u := by
      rw [← hu, ← hy]; unfold State.first; ring
    have second : P.B * w.second (P.frame θ) =
        (P.orb t θ).y - (1 - P.δ) * (P.orb t θ).u := by
      rw [← hu, ← hy]; unfold State.second Frame.a frame; ring
    have third : P.B * w.third (P.frame θ) = (P.orb t θ).y + ((P.orb t θ).W -
        (7 - θ) * (P.orb t θ).y) - (θ + (3 - θ) * P.δ) * (P.orb t θ).u := by
      rw [← hu, ← hy, ← hW]; unfold State.third Frame.b Frame.K frame; ring
    simp only [Replay.realStep, Replay.weights, State.add, raw, Matrix.cons_val_zero,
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
  let f := P.frame θ
  let g := p.γ / p.R
  have g0 : 0 < g := div_pos gp rp
  have G : p.R * g = p.γ := by dsimp only [g]; field_simp
  have d0 := P.δ_pos
  have d1 := P.δ_le
  have e0 := P.ε_pos
  have M0 : 0 < P.M θ := (P.model h).M_pos
  have s0 : 0 < f.s := mul_pos M0 d0
  have s1 : f.s ≤ 1/1000 := by
    have t := (mul_le_mul_of_nonneg_right (P.M_mem h).2 P.β_pos.le).trans P.tall
    have b := P.B_pos
    change P.M θ * (P.B * P.δ) ≤ _ at t
    change P.M θ * P.δ ≤ _
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad b]
  have ha : (Param.lift f).a ∈ Ico (0:ℝ) 1 := by
    change 1 - P.δ ∈ _
    constructor <;> linarith
  have hb : 0 ≤ (Param.lift f).b := by
    change 0 ≤ θ + (3 - θ) * P.δ
    nlinarith [h.1, h.2]
  have hk : 0 ≤ (Param.lift f).k := by change 0 ≤ 3 - θ; linarith [h.2]
  have hm : 0 ≤ (Param.lift f).m := by change 0 ≤ 1 - (1 - P.δ)^2; nlinarith
  have hz : (Param.lift f).z ≤ 1 := by
    change (θ + (3 - θ) * P.δ)^2 + (3 - θ)^2 * (1 - (1 - P.δ)^2) + f.s ≤ 1
    have b1 : θ + (3 - θ) * P.δ ≤ 69/100 := (P.model h).shape.b_mem.2
    have b0 : 0 ≤ θ + (3 - θ) * P.δ := hb
    have k2 : (3 - θ)^2 ≤ 6 := by nlinarith [h.1, h.2]
    have m2 : 1 - (1 - P.δ)^2 ≤ 2 * P.δ := by nlinarith
    have km := mul_le_mul k2 m2 hm (by norm_num)
    nlinarith
  have dist : (2 / (1 - (Param.lift f).a) + (1 + (Param.lift f).b + (Param.lift f).k *
      (1 + (Param.lift f).a))^2 / (Param.lift f).s) * g^2 = 1 := by
    change (2 / (1 - (1 - P.δ)) + (1 + (θ + (3 - θ) * P.δ) + (3 - θ) * (1 + (1 - P.δ)))^2 /
      ((7 - θ)^2 / P.ε * P.δ)) * (p.γ / p.R)^2 = 1
    have A0 : 0 < 7 - θ := by linarith [h.2]
    have num : 1 + (θ + (3 - θ) * P.δ) + (3 - θ) * (1 + (1 - P.δ)) = 7 - θ := by ring
    have inner : 2 / (1 - (1 - P.δ)) + (7 - θ)^2 / ((7 - θ)^2 / P.ε * P.δ) =
        (2 + P.ε) / P.δ := by
      have part : (7 - θ)^2 / ((7 - θ)^2 / P.ε * P.δ) = P.ε / P.δ := by field_simp
      rw [part, show 1 - (1 - P.δ) = P.δ by ring, ← add_div]
    have ratio : p.R / p.γ * (p.γ / p.R) = 1 := by field_simp
    rw [num, inner, ← cond, mul_div_assoc, div_self d0.ne', mul_one, ← mul_pow, ratio, one_pow]
  obtain ⟨cal, rad⟩ := SeparableLogisticMixedData.exact_data hn (Param.lift f) ha hb hk hm s0 hz
    g0 rp G dist
  refine ⟨⟨SeparableLogisticMixedData.observations hn (Param.lift f), cal, rad⟩, fun t ht => ?_⟩
  refine Physical.pulse_misses hn f P.B η rp rate hm s0.le t (fun j hj => ?_) t le_rfl
  obtain ⟨hu, hy, _⟩ := P.orbit_eq θ j
  rcases live j (by omega) with q | q
  · refine ⟨0, target.trans_le (q.trans_eq ?_)⟩
    change _ = Real.sigmoid (-(P.B * State.first _))
    rw [sigmoid_eq, ← hu, ← hy]
    congr 1
    unfold State.first
    ring
  · refine ⟨1, target.trans_le (q.trans_eq ?_)⟩
    change _ = Real.sigmoid (-(P.B * State.second _ _))
    rw [sigmoid_eq, ← hu, ← hy]
    congr 1
    unfold State.second Frame.a
    change _ = P.B * (-(1 - P.δ) * _ + _)
    ring

end Plan

end LongTails.Proofs.SeparableLogisticPairRuns
