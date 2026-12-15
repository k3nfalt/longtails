import LongTails.Proofs.AdaptiveGeometryEpoch
import LongTails.Proofs.Execution

open Matrix OracleTemplate LongTails.Setups.HiddenGeometry LongTails.Algorithms.AdaptiveGeometry

namespace LongTails.Proofs.AdaptiveGeometry

variable {p : Public}

noncomputable def roundStep (p : Public) (g : Point p.d → Point p.d) (r : Run p.d) : Run p.d :=
  advance p r (step g r.current)

structure Schedule (p : Public) (g : Point p.d → Point p.d) (n : ℕ) (r : Run p.d) : Prop where
  count : n + 1 = r.T + r.k
  time : r.k < r.T
  epoch : r.current = (step g)^[r.k] (start p.d p.R p.ε r.T)
  last : r.T = 1 ∨ ∃ K, r.T = 2 * K ∧ r.output = ((step g)^[K] (start p.d p.R p.ε K)).y

lemma schedule (p : Public) (g : Point p.d → Point p.d) (n : ℕ) :
    Schedule p g n ((roundStep p g)^[n] (initial p)) := by
  induction n with
  | zero => exact ⟨rfl, Nat.zero_lt_one, rfl, Or.inl rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (roundStep p g)^[n] (initial p) = r at *
    have hc := ih.count
    have ht := ih.time
    have he := ih.epoch
    unfold roundStep advance
    split
    · rename_i h
      refine ⟨?_, ?_, rfl, Or.inr ⟨r.T, rfl, ?_⟩⟩
      · dsimp; omega
      · dsimp; omega
      · dsimp
        change r.k.succ = r.T at h
        rw [he, ← Function.iterate_succ_apply' (step g), h]
    · refine ⟨?_, ?_, ?_, ih.last⟩
      · dsimp; omega
      · dsimp; omega
      · dsimp only
        rw [he, Function.iterate_succ_apply']

lemma execute_rounds (p : Public) (g : Point p.d → Point p.d)
    (O : Oracle (Point p.d) (Point p.d)) (ho : ∀ k seed x, O.answer k (0, x) seed = g x)
    (n : ℕ) (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (algorithm p) (fun _ => 2 * n) seed ξ =
      ((roundStep p g)^[n] (initial p)).output := by
  rw [execute_eq_of_answer_eq O g (fun k x s => ho k s x), execute_iterate,
    Function.iterate_mul]
  let a := algorithm p
  let one := fun st : a.State => a.update st (g (a.query st).2)
  have h : (one^[2])^[n] (a.initial seed) = ((roundStep p g)^[n] (initial p), none) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (roundStep p g), ih]
      rfl
  exact congrArg a.output h

lemma accuracy {q : Geometry} {f : Point q.d → ℝ} {g : Point q.d → Point q.d} {u : Point q.d}
    (hp : Valid q) (m : Model q f g u) (N : ℕ) (hN : threshold q ≤ N) :
    f ((roundStep q.toPublic g)^[4 * N] (initial q.toPublic)).output - f u ≤ q.ε := by
  have h := schedule q.toPublic g (4 * N)
  have hc := h.count
  have ht := h.time
  have hpos : 0 < N := by exact_mod_cast (threshold_pos hp).trans_le hN
  rcases h.last with h1 | ⟨K, hK, ho⟩
  · omega
  rw [ho]
  exact epoch_accuracy hp m (hN.trans (by exact_mod_cast (show N ≤ K by omega)))

end LongTails.Proofs.AdaptiveGeometry
