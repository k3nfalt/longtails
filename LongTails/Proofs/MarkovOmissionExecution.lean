import LongTails.Proofs.MarkovOmissionOracle
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory
open scoped Classical

namespace LongTails.Proofs.MarkovOmission

open AbcHardOracle AbcHardFunction
open LongTails.Setups.MarkovSmoothNonconvex (Params)

variable {n M D s H N : ℕ} [NeZero M] [NeZero H]
  {p : Params} {S : Scale} {r : unitInterval} {δ : ℝ}
  (B : Layout p.d (n+1) M D) (c : Fin D)
  (A : Algorithm (Space p.d) (Space p.d) (Space p.d))

noncomputable def readPoint (S : Scale) (x0 : Space p.d) (a : A.State) :=
  toUnit S x0 (A.query a).2

noncomputable def advance (S : Scale) (a : A.State) (y : Space p.d) :=
  A.update a ((S.a/S.lam) • y)

lemma actual (S : Scale) (w : Word (n+1) M D)
    (ω : ℕ → Draw M s H) (a : A.Seed) (N : ℕ) (hr : ∀ t < N, (ω t).2 ≠ 0) :
    execute (provider B w S p.x0 c s H r) A (fun _ => N) a ω =
    A.output (traceState B c (fun t => (ω t).1) (readPoint A S p.x0) (advance A S)
      (A.initial a) w N) := by
  let g := fun t (q : Fin 1 × Space p.d) => answer B w S p.x0 c s H q.2 (ω t)
  rw [execute_indexed_of_answer (provider B w S p.x0 c s H r) A N a ω g (fun _ query => by cases query; rfl)]
  have he (k : ℕ) (hk : k ≤ N) :
      ((fun sc : A.State × ℕ => (A.update sc.1 (g sc.2 (A.query sc.1)), sc.2+1))^[k]
        (A.initial a, 0)) =
      (traceState B c (fun t => (ω t).1) (readPoint A S p.x0) (advance A S)
        (A.initial a) w k, k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [g, answer, correct, ite_eq_right (hr k hk), zero_smul, add_zero]
      rfl
  rw [he N le_rfl]

variable (h : Design p n M D s H N S r δ)
include h

lemma safe_large (ω : ℕ → Draw M s H) (a : A.Seed) (w : Word (n+1) M D)
    (hg : charge n N ω < n)
    (hs : ∀ t : Fin (N+1), safe B c (fun t => (ω t).1) (readPoint A S p.x0)
      (advance A S) (A.initial a) N (fun b => toUnit S p.x0 (A.output b)) w t) :
    3*p.ε ≤ ‖gradient (loss B w S p.x0)
      (execute (provider B w S p.x0 c s H r) A (fun _ => N) a ω)‖ := by
  obtain ⟨ht,hr⟩ := charge_enough n N ω hg
  rw [actual B c A S w ω a N hr, loss_grad, norm_smul, h.ratio, Real.norm_of_nonneg
    (mul_nonneg (by norm_num) h.eps.le)]
  let x := toUnit S p.x0 (A.output (traceState B c (fun t => (ω t).1)
    (readPoint A S p.x0) (advance A S) (A.initial a) w N))
  suffices 1/20 ≤ ‖force B w x‖ by
    change 3*p.ε ≤ 60*p.ε * ‖force B w x‖
    nlinarith [h.eps]
  by_cases hx : ‖x‖ ≤ 2 * radius n
  · have hq := hs (Fin.last N)
    simp only [safe, observe, Fin.val_last, ite_true] at hq
    have hn := small_slots B w h.pos x (Fin.last n) (fun j => hq hx (Fin.last n,j) (.inl ht))
    exact force_large B w x (by linarith)
  · rw [force_outside _ _ _ (le_of_not_ge hx), wallGrad_norm, le_div_iff₀ (radius_pos n)]
    linarith [radius_pos n]

omit [NeZero M] [NeZero H] in
lemma few_bad (ω : ℕ → Draw M s H) (a : A.Seed) :
    8 * (∑ w, if ∃ t : Fin (N+1), ¬safe B c (fun t => (ω t).1)
      (readPoint A S p.x0) (advance A S) (A.initial a) N (fun b => toUnit S p.x0 (A.output b)) w t
      then (1 : ℝ) else 0) ≤ Fintype.card (Word (n+1) M D) := by
  have hh := bad_count B c (fun t => (ω t).1) (readPoint A S p.x0) (advance A S)
    (A.initial a) h.pos h.gate N (fun b => toUnit S p.x0 (A.output b))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hh
  have hr := h.room
  have hpos : 0 < (D : ℝ) * (cutoff M)^2 := by
    have hD : 0 < D := Nat.zero_lt_of_lt c.isLt
    have hm := h.pos
    unfold cutoff
    positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith [mul_le_mul_of_nonneg_right hr
    (Nat.cast_nonneg (Fintype.card (Word (n+1) M D)))]

end LongTails.Proofs.MarkovOmission
