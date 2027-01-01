import LongTails.Setups.CorruptedStochasticStationarity
import LongTails.Proofs.Execution

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type}

lemma history_succ (x y : ℕ → E) (n : ℕ) :
    history x y (n+1) = history x y n ++ [((0, x n), y n)] := by
  simp [history, List.range_succ]

lemma execute_transcript (O : Oracle E E) (A : Algorithm E E E)
    (s : A.Seed) (w : Tape O) (N : ℕ) (u : ℕ → A.State) (x y : ℕ → E)
    (h0 : u 0 = A.initial s)
    (hq : ∀ i < N, (A.query (u i)).2 = x i)
    (hr : ∀ i < N, y i = reply O w x y i)
    (hu : ∀ i < N, u (i+1) = A.update (u i) (y i)) :
    execute O A (fun _ => N) s w = A.output (u N) := by
  let F := fun sc : A.State × List ((Fin 1 × E) × E) =>
    let query := A.query sc.1
    let r := O.answer sc.2 query (w sc.2.length)
    (A.update sc.1 r, sc.2 ++ [(query, r)])
  have ht (i : ℕ) (hi : i ≤ N) :
      F^[i] (A.initial s, []) = (u i, history x y i) := by
    induction i with
    | zero => simp [history, h0]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have he : A.query (u i) = (0, x i) := Prod.ext (Subsingleton.elim _ _) (hq i hi)
      dsimp only [F]
      rw [he, history_succ, hu i hi]
      have h := hr i hi
      unfold reply at h
      rw [← h]
  rw [execute_indexed]
  exact congrArg (fun sc => A.output sc.1) (ht N le_rfl)

lemma reply_congr (O : Oracle E E) {w w' : Tape O} {x x' y y' : ℕ → E} {n : ℕ}
    (hw : ∀ i ≤ n, w i = w' i) (hx : ∀ i ≤ n, x i = x' i)
    (hy : ∀ i < n, y i = y' i) :
    reply O w x y n = reply O w' x' y' n := by
  have hh : history x y n = history x' y' n := by
    apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    rw [hx i h.le, hy i h]
  unfold reply
  rw [hh, hx n le_rfl, hw _ (by simp [history])]

end

end LongTails.Proofs.CorruptionClippedSearch
