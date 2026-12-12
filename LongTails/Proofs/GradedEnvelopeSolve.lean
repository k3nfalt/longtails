import LongTails.Proofs.GradedEnvelopeGeometry
import LongTails.Proofs.RecursiveEnvelopeExecution

namespace LongTails.Proofs.GradedEnvelope

open OracleTemplate LongTails.Algorithms.GradedEnvelope
open RecursiveEnvelopeGeometry RecursiveEnvelopeExecution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Accurate {cost : ℝ → ℕ} (child : (δ : ℝ) → E → QueryPlan E E E (cost δ))
    (reply : ℕ → E → E) (a : ℝ) (g : E → E) : Prop :=
  ∀ δ, 0 < δ → δ ≤ 1 → ∀ k x,
    ‖evalAt reply (child δ x) k - g x‖ ^ 2 ≤ a * (1 + δ) * ‖g x‖ ^ 2

lemma solve_invariant {cost : ℝ → ℕ} {child : (δ : ℝ) → E → QueryPlan E E E (cost δ)}
    {reply : ℕ → E → E} {b e ρ Q : ℝ} {u c : E} {φ : E → ℝ} {g : E → E}
    (hb : 1 ≤ b) (he : 0 < e) (hQ : Q * weight b ^ 2 ≤ 9 / 32)
    (h : Model Q φ (fun t => u - g (point ρ c t)))
    (hp : φ ((1 - radiusSq b) • u) = 0) (hφ : ∀ t, 0 ≤ φ t)
    (hc : Accurate child reply (radiusSq b) g) (n k : ℕ) {s : E × E}
    (hs : Certified φ u (radiusSq b) (slack b e n) s) :
    Certified φ u (radiusSq b) e (evalAt reply (solve child b e ρ c n s) k) := by
  induction n generalizing s k with
  | zero => simpa [solve, evalAt, slack] using hs
  | succ n ih =>
      erw [solve, evalAt_bind]
      apply ih
      obtain ⟨ht, ht1, ha, _, hat⟩ := weight_bounds hb
      obtain ⟨hd, hd1⟩ := request_bounds hb he n
      rw [show slack b e (n + 1) = slack b e n * (1 + weight b / 2) by
        unfold slack; rw [pow_succ]; ring] at hs
      apply advance h ht ht1 ha.le hat hQ hd.le hd1 (min_le_right _ _) hp hφ hs
      simp only [sub_sub_cancel]
      exact hc _ hd hd1 _ _

variable [CompleteSpace E]

lemma solve_accuracy {cost : ℝ → ℕ} {child : (δ : ℝ) → E → QueryPlan E E E (cost δ)}
    {reply : ℕ → E → E} {b e μ : ℝ} {f : E → ℝ} {g : E → E}
    (hb : 1 ≤ b) (he : 0 < e) (he1 : e ≤ 1) (hμ : 0 < μ)
    (h : Model (b ^ 2 * μ) f g)
    (hc : Accurate child reply (radiusSq b) g) (c : E) (k : ℕ) :
    let ρ := (1 - radiusSq b) * μ
    let s := evalAt reply (solve child b e ρ c (steps b e) (0, 0)) k
    let u := envelopeField g μ c
    ‖s.2 - u‖ ^ 2 ≤ radiusSq b * (1 + e) * ‖u‖ ^ 2 ∧
      f (point ρ c s.1) ≤ envelope f g μ c := by
  intro ρ s u
  let a := radiusSq b
  let p := prox g μ c
  let φ := potential f ρ a c p u
  obtain ⟨ht, _, ha, ha1, _⟩ := weight_bounds hb
  have hb0 : 0 < b := by linarith
  have hρ : 0 < ρ := mul_pos (by linarith) hμ
  have hu : u = μ • (c - p) := rfl
  have hx : point ρ c ((1 - a) • u) = p := center_point hμ (by linarith) hu
  have hp : φ ((1 - a) • u) = 0 := by simp [φ, potential, hx]
  have hd : u - g (point ρ c ((1 - a) • u)) = 0 := by
    rw [hx, show g p = u from h.prox_field hμ c, sub_self]
  have hm := potential_model (a := a) h hρ c p u
  have hφ (x : E) : 0 ≤ φ x := by
    have hl := hm.lower ((1 - a) • u) x
    change φ _ + _ ≤ φ x at hl
    rw [hp, hd, inner_zero_left, add_zero] at hl
    exact hl
  have hQ : b ^ 2 * μ / ρ ≤ 9 / 8 * b ^ 2 := by
    rw [div_le_iff₀ hρ]
    change _ ≤ 9 / 8 * b ^ 2 * ((1 - radiusSq b) * μ)
    linarith only [mul_le_mul_of_nonneg_right ha1 (show 0 ≤ b ^ 2 * μ by positivity),
      show 0 ≤ b ^ 2 * μ by positivity]
  have hQt : b ^ 2 * μ / ρ * weight b ^ 2 ≤ 9 / 32 := by
    apply (mul_le_mul_of_nonneg_right hQ (sq_nonneg _)).trans
    unfold weight
    field_simp
    norm_num
  have hi := initial hm hb he (hQ.trans (by nlinarith [sq_nonneg b])) hp hd
  have hs : Certified φ u a e s := solve_invariant hb he hQt hm hp hφ hc _ k hi
  constructor
  · exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hφ s.1))).trans hs.1
  · apply descend hμ ha ha1 hu
    have hmul := mul_le_mul_of_nonneg_left he1 (mul_nonneg ha.le (sq_nonneg ‖u‖))
    exact ⟨hs.1.trans (by unfold a; linarith only [hmul]),
      hs.2.trans (by unfold a; linarith only [hmul])⟩

end LongTails.Proofs.GradedEnvelope
