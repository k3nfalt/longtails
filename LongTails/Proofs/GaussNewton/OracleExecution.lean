import LongTails.GaussNewtonOracle
import LongTails.Proofs.Execution

namespace LongTails.GaussNewtonOracle

open OracleTemplate

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
lemma seen_mono (rows : ℕ → Y → E) : Monotone (seen rows) := by
  intro k l h
  apply Submodule.span_mono
  rintro _ ⟨i, hi, u, rfl⟩
  exact ⟨i, hi.trans_le h, u, rfl⟩

lemma memory_step (r : ℕ → Reply E Y) (k : ℕ) (u : Y) :
    (r k).jacobian.adjoint u ∈ memory r (k + 1) :=
  Submodule.subset_span ⟨k, Nat.lt_succ_self k, u, rfl⟩

variable (A : Algorithm E (Reply E Y) E) (O : Oracle E (Reply E Y))
  (s : A.Seed) (ξ : (k : ℕ) → O.Seed k)

def trace (k : ℕ) : A.State × History E Y :=
  (fun t : A.State × History E Y ↦
    let q := A.query t.1
    let r := O.answer t.2 q (ξ t.2.length)
    (A.update t.1 r, t.2 ++ [(q, r)]))^[k] (A.initial s, [])

def replies (k : ℕ) : Reply E Y :=
  let t := trace A O s ξ k
  O.answer t.2 (A.query t.1) (ξ t.2.length)

omit [CompleteSpace E] [CompleteSpace Y] in
lemma state_eq_trace (k : ℕ) : state A s (replies A O s ξ) k = (trace A O s ξ k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state, ih]
    unfold trace
    rw [Function.iterate_succ_apply']
    rfl

omit [CompleteSpace E] [CompleteSpace Y] in
lemma execution_output (b : Fin 1 → ℕ) :
    execute O A b s ξ = A.output (state A s (replies A O s ξ) (b 0)) := by
  have hb : b = fun _ ↦ b 0 := funext fun i ↦ congrArg b (Subsingleton.elim i 0)
  conv_lhs => rw [hb]
  rw [state_eq_trace]
  exact execute_indexed O A (b 0) s ξ

lemma replies_exact (I : Instance E Y) (hO : Exact I O) (k : ℕ) :
    let r := replies A O s ξ
    let x := (A.query (state A s r k)).2
    (r k).residual = I.F x ∧ (r k).jacobian = I.J x := by
  dsimp only
  rw [state_eq_trace, replies, hO]
  exact ⟨rfl, rfl⟩

omit [CompleteSpace E] [CompleteSpace Y] in
lemma reply_in_trace {i k : ℕ} (hik : i < k) :
    ∃ e ∈ (trace A O s ξ k).2, e.2 = replies A O s ξ i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have unfold_history : (trace A O s ξ (k+1)).2 = (trace A O s ξ k).2 ++
        [(A.query (trace A O s ξ k).1,replies A O s ξ k)] := by
      unfold trace
      rw [Function.iterate_succ_apply']
      rfl
    rw [unfold_history]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | rfl
    · obtain ⟨e, he, hr⟩ := ih h
      exact ⟨e, List.mem_append_left _ he, hr⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

lemma value_exact (I : Instance E Y) (hO : Exact I O) (k : ℕ) {v : E}
    (hv : v ∈ memory (replies A O s ξ) (k+1)) : (replies A O s ξ k).value v = I.F v := by
  let r := replies A O s ξ
  let t := trace A O s ξ k
  let x := (A.query t.1).2
  have jac : (r k).jacobian = I.J x := by
    change (O.answer t.2 (A.query t.1) _).jacobian = _
    rw [hO]
    rfl
  have incl : memory r (k+1) ≤ available t.2 (I.J x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, u, rfl⟩
    apply Submodule.subset_span
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · obtain ⟨e, he, hr⟩ := reply_in_trace A O s ξ h
      exact Or.inr ⟨e, he, u, by rw [hr]⟩
    · exact Or.inl ⟨u, congrArg (fun D : E →L[ℝ] Y ↦ D.adjoint u) jac.symm⟩
  change (O.answer t.2 (A.query t.1) _).value v = _
  rw [hO]
  simp [answer, x, incl hv]

lemma span_obstruction (I : Instance E Y) {K : ℕ} (hA : SpanAlgorithm A)
    (b : Fin 1 → ℕ) (hb : b 0 ≤ K) {P : E → Prop}
    (h : ∀ q : ℕ → E, (∀ k, q k ∈ seen (fun i ↦ (I.J (q i)).adjoint) k) →
      ∀ x ∈ seen (fun i ↦ (I.J (q i)).adjoint) K, P x)
    (hO : Exact I O) : P (execute O A b s ξ) := by
  let r := replies A O s ξ
  let q := fun k ↦ (A.query (state A s r k)).2
  have hm (k : ℕ) : memory r k = seen (fun i ↦ (I.J (q i)).adjoint) k := by
    unfold memory
    congr 1
    funext i
    rw [(replies_exact A O s ξ I hO i).2]
  rw [execution_output]
  apply h q (fun k ↦ hm k ▸ (hA s r k).1)
  apply seen_mono _ hb
  exact hm _ ▸ (hA s r _).2

end LongTails.GaussNewtonOracle
