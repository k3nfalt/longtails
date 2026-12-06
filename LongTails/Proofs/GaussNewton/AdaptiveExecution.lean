import LongTails.Algorithms.BacktrackingGaussNewton
import LongTails.Proofs.GaussNewton.MethodExecution

noncomputable section
open OracleTemplate LongTails.GaussNewtonOracle LongTails.Algorithms.GaussNewton
namespace GaussNewton.Upper

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma backtracking_allowed (three strong : Bool) (initial : ℝ) :
    SpanAlgorithm (backtracking (E := E) (Y := Y) three strong initial) := by
  intro seed r k
  let A := backtracking (E := E) (Y := Y) three strong initial
  let t : ℕ → E × ℝ := state A seed r
  have pts (i : ℕ) : (t i).1 ∈ memory r i := by
    induction i with
    | zero => exact (memory r 0).zero_mem
    | succ i ih =>
      let M := 2^(firstTrial three strong (t i).1 (r i) (t i).2)*(t i).2
      obtain ⟨u,hu⟩ := step_range three M (r i)
      exact (memory r (i+1)).add_mem (seen_mono _ (Nat.le_succ i) ih) (hu ▸ memory_step r i u)
  exact ⟨pts k,pts k⟩

lemma backtracking_execution (three strong : Bool) {s₀ L : ℝ} (hs₀ : 0 < s₀) (hL : 0 ≤ L)
    (I : Instance E Y) (hs : Smooth I L) (O : Oracle E (Reply E Y)) (ho : Exact I O)
    (seed : (backtracking (E := E) (Y := Y) three strong s₀).Seed) (ξ : (k : ℕ) → O.Seed k) :
    let A := backtracking (E := E) (Y := Y) three strong s₀
    let r := replies A O seed ξ
    let t : ℕ → E × ℝ := state A seed r
    let x := fun k ↦ (t k).1
    let i := fun k ↦ firstTrial three strong (x k) (r k) (t k).2
    let M := fun k ↦ (2:ℝ)^(i k)*(t k).2
    AcceptedRun three I.F I.J x M ∧
      (strong = true → ∀ k, ‖I.F (x (k+1))‖ ≤
        ‖I.F (x k)+I.J (x k) (x (k+1)-x k)‖+M k/2*‖x (k+1)-x k‖^2) ∧
      (∀ k, M k ≤ max s₀ (2*L)) ∧
      (∀ N : ℕ, 0 < N → ∑ k ∈ Finset.range N, ((i k:ℝ)+1) ≤
        2*N+Real.logb 2 (max s₀ (2*L)/(2*s₀))) ∧
      ∀ b : Fin 1 → ℕ, execute O A b seed ξ = x (b 0) := by
  classical
  intro A r t x i M
  have pos (k : ℕ) : 0 < (t k).2 := by
    induction k with
    | zero => exact hs₀
    | succ k ih =>
      change 0 < 2^(i k)*(t k).2/2
      positivity
  have positive (k : ℕ) : 0 < M k := mul_pos (by positivity) (pos k)
  have current (k : ℕ) := replies_exact A O seed ξ I ho k
  have jet (k) : (r k).residual = I.F (x k) ∧ (r k).jacobian = I.J (x k) := current k
  have probe (k : ℕ) (a : ℝ) :
      (r k).value (x k+step three a (r k)) = I.F (x k+step three a (r k)) := by
    apply value_exact A O seed ξ I ho k
    have hx := (backtracking_allowed three strong s₀ seed r k).1
    obtain ⟨u,hu⟩ := step_range three a (r k)
    exact (memory r (k+1)).add_mem (seen_mono _ (Nat.le_succ k) hx) (hu ▸ memory_step r k u)
  have accepts_above (k : ℕ) (a : ℝ) (ha : L ≤ a) : accepts three strong (x k) (r k) a := by
    unfold accepts
    dsimp only
    rw [probe, (jet k).1, (jet k).2, localModel_eq]
    refine ⟨model_majorization three I.F I.J (x k) _ hL ha hs.1 hs.2, fun _ ↦ ?_⟩
    apply (LongTails.Proofs.GaussNewtonMajorization.norm_majorization I.F I.J hL hs.1 hs.2 _ _).trans
    gcongr
  have ex (k) := finite_trial (pos k) _ (accepts_above k)
  have idx (k) : i k = Nat.find (ex k) := by simp [i,firstTrial,ex k]
  have accepted (k) : accepts three strong (x k) (r k) (M k) := by
    change accepts _ _ _ _ ((2:ℝ)^(i k)*(t k).2)
    rw [idx]
    exact Nat.find_spec (ex k)
  have reject (k j : ℕ) (hj : j < i k) : (2:ℝ)^j*(t k).2 < L := by
    rw [idx] at hj
    exact lt_of_not_ge fun h ↦ Nat.find_min (ex k) hj (accepts_above k _ h)
  have count (N : ℕ) (hN : 0 < N) := backtracking_count (fun k ↦ (t k).2) i hs₀
    (fun _ ↦ rfl) reject N hN
  have diff (k) : x (k+1)-x k = step three (M k) (r k) := add_sub_cancel_left _ _
  have value (k) : x (k+1) = x k+step three (M k) (r k) := rfl
  refine ⟨⟨positive,?_,?_⟩,?_,(count 1 (by decide)).1,fun N hN ↦ (count N hN).2,
    fun b ↦ execution_output A O seed ξ b⟩
  · intro k
    rw [diff,←localModel_eq,←(jet k).1,←(jet k).2]
    exact (step_properties three _ _ (positive k)).1
  · intro k
    have h := (accepted k).1
    rw [probe, (jet k).1, (jet k).2, localModel_eq] at h
    rw [diff,value]
    exact h
  · intro hstrong k
    have h := (accepted k).2 hstrong
    rw [probe, (jet k).1, (jet k).2] at h
    rw [diff,value]
    exact h

end GaussNewton.Upper
