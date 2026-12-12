import LongTails.Proofs.RelativeMonotoneExposure
import LongTails.Proofs.Execution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open OracleTemplate MeasureTheory

namespace LongTails.Proofs.RelativeMonotone.Data

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {N M : ℕ} (d : Data E N) (J : Slots E N M →ₗᵢ[ℝ] D)
  (L : ℝ) (A : Algorithm D D D 1)

abbrev actual (s : Key N M) : Oracle D D 1 where
  answer _ q _ := L • d.reply J s q.2

def state (s : Key N M) (a : A.Seed) : ℕ → A.State
  | 0 => A.initial a
  | k+1 =>
    let v := state s a k
    A.update v (L • d.sim J s k (A.query v).2)

lemma state_prefix (s t : Key N M) (a : A.Seed) {k : ℕ} (hk : k ≤ N)
    (he : ∀ i : Fin (N+1), i.val < k → s i = t i) :
    d.state J L A s a k = d.state J L A t a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [state, ih (by omega) (fun i hi => he i (by omega)),
      d.sim_prefix J s t (show k < N from hk) _ he]

def track (b : ℕ) (a : A.Seed) (s : Key N M) (k : Fin (N+1)) : D :=
  let v := d.state J L A s a k.val
  if k.val < b then (A.query v).2 else A.output v

lemma track_cost (b : ℕ) (a : A.Seed) :
    (M : ℝ) * ∑ s, d.cost J (d.track J L A b a) s ≤
      ((N : ℝ)+1)^2 * Fintype.card (Key N M) := by
  apply d.cost_sum
  intro s t k he
  simp only [track, d.state_prefix J L A s t a (Nat.le_of_lt_succ k.isLt) he]

def outcome (b : ℕ) (s : Key N M) (ω : A.Seed × (ℕ → Unit)) : D :=
  execute (d.actual J L s) A (fun _ => b) ω.1 ω.2

lemma trace_agrees (b : ℕ) (hb : b ≤ N) (s : Key N M) (ω : A.Seed × (ℕ → Unit))
    (h : d.cost J (d.track J L A b ω.1) s ≤ d.β ^ 2) :
    d.outcome J L A b s ω = A.output (d.state J L A s ω.1 b) := by
  let step := fun v : A.State => A.update v (L • d.reply J s (A.query v).2)
  have he (k : ℕ) (hk : k ≤ b) :
      step^[k] (A.initial ω.1) = d.state J L A s ω.1 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hg := d.cost_good J _ s h ⟨k, by omega⟩
      simp only [track, ite_eq_left (show k < b from hk)] at hg
      rw [Function.iterate_succ_apply', ih (by omega), state]
      dsimp only [step]
      rw [d.agree J s (show k ≤ N by omega) hg]
  rw [outcome, execute_eq_of_answer_eq _ (fun x => L • d.reply J s x) (by intros; rfl),
    execute_iterate (fun x => L • d.reply J s x) A b ω.1]
  exact congrArg A.output (he b le_rfl)

def loss (b : ℕ) (s : Key N M) (ω : A.Seed × (ℕ → Unit)) : ℝ :=
  ‖L • d.field J s (d.outcome J L A b s ω)‖

lemma path_bound (b : ℕ) (hb : b ≤ N) (s : Key N M) (ω : A.Seed × (ℕ → Unit))
    {ε : ℝ} (hε : 0 < ε) (hL : 0 < L) (hr : 6 * ε ≤ L * d.μ * d.R) :
    2 * ε * d.β ^ 2 ≤ d.loss J L A b s ω * d.β ^ 2 +
      2 * ε * d.cost J (d.track J L A b ω.1) s := by
  by_cases h : d.cost J (d.track J L A b ω.1) s ≤ d.β ^ 2
  · have hg := d.cost_good J _ s h ⟨b, by omega⟩
    simp only [track, lt_self_iff_false, ite_false] at hg
    have hn : d.safe J s N (d.outcome J L A b s ω) := by
      rw [d.trace_agrees J L A b hb s ω h]
      exact fun i hi => hg i (hb.trans hi)
    have hd := (d.distance J s hn).1
    have hc : 0 ≤ d.cost J (d.track J L A b ω.1) s := by
      unfold cost exposure
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      split <;> positivity
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [loss, norm_smul, Real.norm_eq_abs, abs_of_pos hL, field]
    apply le_trans _ (mul_le_mul_of_nonneg_left (d.linear_lower _ _) hL.le)
    linarith only [hr, mul_le_mul_of_nonneg_left hd (mul_nonneg hL.le d.hμ.le)]
  · have hn : 0 ≤ d.loss J L A b s ω := norm_nonneg _
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity))

lemma aggregate (b : ℕ) (hb : b ≤ N) (ω : A.Seed × (ℕ → Unit))
    {ε : ℝ} (hε : 0 < ε) (hL : 0 < L) (hr : 6 * ε ≤ L * d.μ * d.R)
    (hm : 4 * ((N : ℝ)+1)^2 ≤ M * d.β ^ 2) :
    (Fintype.card (Key N M) : ℝ) * (3 * ε / 2) ≤ ∑ s, d.loss J L A b s ω := by
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    d.path_bound J L A b hb s ω hε hL hr)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] at hp
  have hm' : 0 < (M : ℝ) := by
    by_contra! hh
    have := mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg d.β)
    linarith [show (0 : ℝ) < ((N : ℝ)+1)^2 by positivity]
  have hc := d.track_cost J L A b ω.1
  have hu : 4 * (∑ s, d.cost J (d.track J L A b ω.1) s) ≤
      Fintype.card (Key N M) * d.β ^ 2 := by
    apply le_of_mul_le_mul_left _ hm'
    linarith only [hc, mul_le_mul_of_nonneg_right hm
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Key N M)))]
  apply le_of_mul_le_mul_right _ (pow_pos d.hβ 2)
  linarith only [hp, mul_le_mul_of_nonneg_left hu hε.le]

lemma hard (b : ℕ) (hb : b ≤ N) {ε : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hr : 6 * ε ≤ L * d.μ * d.R) (hm : 4 * ((N : ℝ)+1)^2 ≤ M * d.β ^ 2)
    [NeZero M] (P : Measure (A.Seed × (ℕ → Unit))) [IsProbabilityMeasure P] :
    ∃ s, ¬ (Integrable (d.loss J L A b s) P ∧ (∫ ω, d.loss J L A b s ω ∂P) ≤ ε) := by
  by_contra! h
  have hi : ∀ s, Integrable (d.loss J L A b s) P := fun s => (h s).1
  have he := integral_mono (μ := P) (integrable_const _)
    (integrable_finsetSum _ (fun i _ => hi i)) (d.aggregate J L A b hb · hε hL hr hm)
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _
    (fun i _ => hi i)] at he
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun s _ => (h s).2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have hc : 0 < (Fintype.card (Key N M) : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith only [he, hu, mul_pos hc hε]

end LongTails.Proofs.RelativeMonotone.Data
