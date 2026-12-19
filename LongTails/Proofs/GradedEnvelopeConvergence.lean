import LongTails.Proofs.GradedEnvelopeSolve

namespace LongTails.Proofs.GradedEnvelope

open OracleTemplate LongTails.Algorithms.GradedEnvelope
open RecursiveEnvelopeGeometry RecursiveEnvelopeExecution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def tower (f : E → ℝ) (g : E → E) (L b : ℝ) : ℕ → (E → ℝ) × (E → E)
  | 0 => (f, g)
  | i + 1 =>
      let F := tower f g L b i
      let μ := scale L b (i + 1)
      (envelope F.1 F.2 μ, envelopeField F.2 μ)

lemma tower_model {L b : ℝ} {f : E → ℝ} {g : E → E} (h : Model L f g)
    (hb : 1 ≤ b) (i : ℕ) :
    Model (scale L b i) (tower f g L b i).1 (tower f g L b i).2 := by
  induction i with
  | zero => simpa [scale, tower] using h
  | succ i ih => exact ih.envelope_model (scale_pos h.pos hb _)

lemma tower_min {L b : ℝ} {f : E → ℝ} {g : E → E} (h : Model L f g)
    (hb : 1 ≤ b) {xs : E} (hm : ∀ x, f xs ≤ f x) (i : ℕ) :
    (tower f g L b i).1 xs = f xs ∧ ∀ x, f xs ≤ (tower f g L b i).1 x := by
  induction i with
  | zero => exact ⟨rfl, hm⟩
  | succ i ih =>
      have hh := (tower_model h hb i).envelope_min_value (scale_pos h.pos hb (i + 1))
        (xs := xs) (by simpa only [ih.1] using ih.2)
      simpa only [tower, ih.1] using hh

lemma estimate_accuracy {L b : ℝ} {f : E → ℝ} {g : E → E} (h : Model L f g)
    (hb : 1 ≤ b) {reply : ℕ → E → E}
    (hr : ∀ k x, ‖reply k x - g x‖ ^ 2 ≤ radiusSq b * ‖g x‖ ^ 2) (i : ℕ) :
    Accurate (cost := calls b i) (estimate L b i) reply (radiusSq b) (tower f g L b i).2 := by
  induction i with
  | zero =>
      intro e he _ k x
      have ha := (weight_bounds hb).2.2.1
      exact (hr k x).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right ha.le (by linarith)) (sq_nonneg _))
  | succ i ih =>
      intro e he he1 k c
      have hm := tower_model h hb i
      rw [scale_succ L hb i] at hm
      erw [estimate, evalAt_map]
      exact (solve_accuracy hb he he1 (scale_pos h.pos hb _) hm ih c k).1

lemma recover_accuracy {L b : ℝ} {f : E → ℝ} {g : E → E} (h : Model L f g)
    (hb : 1 ≤ b) {reply : ℕ → E → E}
    (hr : ∀ k x, ‖reply k x - g x‖ ^ 2 ≤ radiusSq b * ‖g x‖ ^ 2)
    (i k : ℕ) (c : E) :
    f (evalAt reply (recover L b i c) k) ≤ (tower f g L b i).1 c := by
  induction i generalizing k c with
  | zero => exact le_rfl
  | succ i ih =>
      have hm := tower_model h hb i
      rw [scale_succ L hb i] at hm
      erw [recover, evalAt_bind]
      exact (ih _ _).trans (solve_accuracy hb (by norm_num : (0 : ℝ) < 1) le_rfl
        (scale_pos h.pos hb _) hm (estimate_accuracy h hb hr i) c k).2

lemma execute_accuracy {L b R α ε : ℝ} {f : E → ℝ} {g : E → E} (h : Model L f g)
    (hb : 1 ≤ b) (hα : α ^ 2 ≤ radiusSq b)
    {xs x : E} (hm : ∀ z, f xs ≤ f z) (hdist : ‖x - xs‖ ≤ R)
    {d : ℕ} (hd : 0 < d) (hs : scale L b d * R ^ 2 ≤ ε)
    (O : Oracle E E) (herr : ∀ k z seed, ‖O.answer k (0, z) seed - g z‖ ≤ α * ‖g z‖)
    {K : ℕ} (hK : 2 * (b * (46 + 15 * Real.log b)) ^ d ≤ K)
    (seed : Unit) (ξ : (n : ℕ) → O.Seed n) :
    f (execute O (output L b d x) (fun _ => K) seed ξ) - f xs ≤ ε := by
  let A := output L b d x
  let reply := fun k z => executeAnswerAt O A seed ξ k (0, z)
  have hr (k : ℕ) (z : E) : ‖reply k z - g z‖ ^ 2 ≤ radiusSq b * ‖g z‖ ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (herr (executeIndexedState O A seed ξ k).2 z (ξ _)) 2
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
  have hc : total b d ≤ K := Nat.cast_le (α := ℝ) |>.mp ((total_bound hb d).trans hK)
  have hex := execute_plan_indexed
    (⟨MeasureTheory.Measure.dirac (), inferInstance⟩ : MeasureTheory.ProbabilityMeasure Unit)
    x x (fun _ => recover L b d x) O seed ξ hc
  change f (execute O A (fun _ => K) seed ξ) - f xs ≤ ε
  have hh : f (execute O A (fun _ => K) seed ξ) ≤ (tower f g L b d).1 x :=
    (congrArg f hex).le.trans (recover_accuracy h hb hr d 0 x)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hg := (tower_model h hb i).envelope_initial_gap (scale_pos h.pos hb (i + 1)) xs x
  rw [(tower_min h hb hm i).1] at hg
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
    (scale_pos h.pos hb (i + 1)).le
  rw [tower] at hh
  dsimp only at hh
  linarith only [hh, hg, hx, hs, mul_nonneg (scale_pos h.pos hb (i + 1)).le (sq_nonneg R)]

end LongTails.Proofs.GradedEnvelope
