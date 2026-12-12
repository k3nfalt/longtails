import LongTails.Proofs.SeparableLogisticPairRuns.Run

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

structure Plan where
  B : ℝ
  δ : ℝ
  ε : ℝ
  N : ℕ
  J : ℕ
  L : ℕ
  B_pos : 0 < B
  δ_pos : 0 < δ
  δ_le : δ ≤ 1/10^4
  ε_pos : 0 < ε
  ε_le : ε ≤ 1/10^6
  heat : ε ≤ B * δ
  tail : exp (-(B / 10)) ≤ 1/10^6
  tall : 41 / ε * (B * δ) ≤ B / 1000
  size : 10^5 * (1 + B * δ) * N ≤ B
  long : 10^30 ≤ B * δ * N
  mild : exp (3 * (B * δ)) ≤ N
  wide : 2 * (log (105 * (1 + B * δ) * N) + 2) ≤ 2^J
  flat : (2:ℝ)^J ≤ B / 10^4
  drift : J * (100 / (B * δ * N) + 4 * 2^J / B) * (1 + B * δ) ≤ 1/10^5
  runs : 41 / ε * (2 * (B * δ) * (L + 3) + 4/100 * log (105 * (1 + B * δ) * N)) ≤ B / 5

namespace Plan

variable (P : Plan)

def β : ℝ := P.B * P.δ
noncomputable def M (θ : ℝ) : ℝ := (7 - θ)^2 / P.ε

noncomputable def raw (θ : ℝ) (w : Scores) : Scores :=
  let p := wt (w.y + w.u)
  let q := wt (w.y - (1 - P.δ) * w.u)
  let r := wt (w.y + (w.W - (7 - θ) * w.y) - (θ + (3 - θ) * P.δ) * w.u)
  ⟨w.u + P.B * (p - q - θ * r), w.y + P.β * (q - (3 - θ) * r), w.W + P.M θ * P.β * r⟩

noncomputable def orb (t : ℕ) (θ : ℝ) : Scores := (P.raw θ)^[t] ⟨0, 0, 0⟩

lemma orb_succ (t : ℕ) (θ : ℝ) : P.orb (t + 1) θ = P.raw θ (P.orb t θ) :=
  Function.iterate_succ_apply' _ _ _

@[fun_prop]
lemma wt_continuous : Continuous wt := by
  unfold wt
  exact continuous_const.div (continuous_const.add continuous_exp) fun x => by positivity

lemma orb_continuous (t : ℕ) : Continuous (fun θ => (P.orb t θ).u) ∧
    Continuous (fun θ => (P.orb t θ).y) ∧ Continuous (fun θ => (P.orb t θ).W) := by
  induction t with
  | zero => exact ⟨continuous_const, continuous_const, continuous_const⟩
  | succ t ih =>
    obtain ⟨hu, hy, hW⟩ := ih
    simp only [orb_succ, raw, M]
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop

abbrev Range : Set ℝ := Icc (65/100 : ℝ) (68/100)

lemma β_pos : 0 < P.β := mul_pos P.B_pos P.δ_pos

lemma M_mem {θ : ℝ} (h : θ ∈ Range) : P.M θ ∈ Icc (39 / P.ε) (41 / P.ε) := by
  unfold M
  constructor <;> refine div_le_div_of_nonneg_right ?_ P.ε_pos.le <;> nlinarith [h.1, h.2]

noncomputable def model {θ : ℝ} (h : θ ∈ Range) : Model where
  B := P.B
  β := P.β
  M := P.M θ
  a := 1 - P.δ
  b := θ + (3 - θ) * P.δ
  θ := θ
  shape := by
    have d := P.δ_pos
    have e := P.δ_le
    have hθ := h
    obtain ⟨t0, t1⟩ := h
    exact ⟨⟨by linarith, by linarith⟩, hθ, ⟨by nlinarith, by nlinarith⟩⟩
  B_pos := P.B_pos
  β_pos := P.β_pos
  M_big := by
    refine le_trans ?_ (P.M_mem h).1
    rw [le_div_iff₀ P.ε_pos]
    linarith [P.ε_le]

variable {P}

lemma model_next {θ : ℝ} (h : θ ∈ Range) (w : Scores) : (P.model h).next w = P.raw θ w := rfl

lemma orb_next {θ : ℝ} (h : θ ∈ Range) (t : ℕ) :
    P.orb (t + 1) θ = (P.model h).next (P.orb t θ) := P.orb_succ t θ

lemma sharp {θ : ℝ} (h : θ ∈ Range) : (P.model h).Sharp := by
  refine ⟨P.tail, ?_, ?_⟩
  · change P.B * P.δ ≤ P.B / 10^4
    nlinarith [P.B_pos, P.δ_le]
  · exact (mul_le_mul_of_nonneg_right (P.M_mem h).2 P.β_pos.le).trans P.tall

lemma lift_heat {θ : ℝ} (h : θ ∈ Range) : 39 ≤ P.M θ * P.β := by
  have t := mul_le_mul_of_nonneg_right (P.M_mem h).1 P.β_pos.le
  have e : 39 ≤ 39 / P.ε * P.β := by
    rw [div_mul_eq_mul_div, le_div_iff₀ P.ε_pos]
    have := P.heat
    unfold β
    linarith
  exact e.trans t

variable (P) in
noncomputable def top : ℝ := 105 * (1 + P.β) * P.N

lemma N_large : 10^30 ≤ P.β * P.N := P.long

lemma N_pos : (0:ℝ) < P.N := by
  have := P.N_large
  have b := P.β_pos
  by_contra! bad
  nlinarith

lemma N_one : (1:ℝ) ≤ P.N := by
  have := P.N_pos
  exact_mod_cast Nat.one_le_cast.mpr (Nat.cast_pos.mp this)

lemma top_large : 10^30 ≤ P.top := by
  unfold top
  nlinarith [P.N_large, P.N_pos]

lemma top_room : 900 * P.top ≤ P.B := by
  have s := P.size
  change 10^5 * (1 + P.β) * P.N ≤ P.B at s
  have n := mul_pos (by linarith [P.β_pos] : 0 < 1 + P.β) P.N_pos
  unfold top
  nlinarith

lemma exp_beta : exp P.β ≤ P.N :=
  (exp_le_exp.mpr (by unfold β; linarith [P.β_pos, show P.β = P.B * P.δ from rfl])).trans P.mild

lemma beta_top : exp (3 * P.β) ≤ P.top := by
  have m : exp (3 * P.β) ≤ P.N := P.mild
  unfold top
  nlinarith [P.β_pos, P.N_pos]

end Plan
end LongTails.Proofs.SeparableLogisticPairRuns
