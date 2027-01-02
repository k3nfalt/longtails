import LongTails.Proofs.SeparableLogisticSquare
import LongTails.Proofs.Execution

open MeasureTheory OracleTemplate
open LongTails.Proofs.SeparableLogisticSquare
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticExecution

lemma loss_zero {p : Params} (D : Data p) : loss D 0 = Real.log 2 := by
  have hn : (p.n : ℝ) ≠ 0 := by exact_mod_cast p.n.ne_zero
  norm_num [loss, hn]

noncomputable def step {p : Params} (D : Data p) (η : ℝ) (w : Point p) : Point p :=
  w - η • gradient D w

noncomputable def stoppedStep {p : Params} (D : Data p) (η : ℝ) (w : Point p) : Point p :=
  if loss D w ≤ p.ε then w else step D η w

lemma execute_stopped (p : Params) (D : Instance p) (η : ℝ)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O)
    (K : ℕ) (w₀ : Point p) (s : (gd p η w₀).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (gd p η w₀) (fun _ => K) s ξ = (stoppedStep D.val η)^[K] w₀ := by
  classical
  rw [execute_eq_of_answer_eq O (answer D.val) (fun h q ω => hO h (0, q) ω), execute_iterate]
  change (fun w => if (answer D.val w).2 then w else step D.val η w)^[K] w₀ = _
  congr 2
  funext w
  simp [answer, stoppedStep]

lemma stopped_reaches {p : Params} (D : Data p) (η : ℝ) {w : Point p} {m K : ℕ}
    (hm : m ≤ K) (hhit : loss D ((step D η)^[m] w) ≤ p.ε) :
    loss D ((stoppedStep D η)^[K] w) ≤ p.ε := by
  have stay (x : Point p) (hx : loss D x ≤ p.ε) (k : ℕ) :
      (stoppedStep D η)^[k] x = x :=
    Function.iterate_fixed (by simp [stoppedStep, hx]) k
  induction m generalizing w K with
  | zero => rwa [stay w hhit K]
  | succ m ih =>
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    by_cases hw : loss D w ≤ p.ε
    · rwa [stay w hw _]
    · rw [Function.iterate_succ_apply, stoppedStep, ite_eq_right hw]
      exact ih (by omega) (by simpa only [Function.iterate_succ_apply] using hhit)

lemma stopped_from {p : Params} (D : Data p) (η : ℝ) (K : ℕ) (w : Point p)
    (hn : ∀ j < K, p.ε < loss D ((step D η)^[j] w)) :
    (stoppedStep D η)^[K] w = (step D η)^[K] w := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (fun j hj => hn j (by omega)),
      stoppedStep, ite_eq_right (not_le_of_gt (hn K (Nat.lt_succ_self K)))]

lemma stopped_of_miss {p : Params} (D : Data p) (η : ℝ) (K : ℕ)
    (hn : ∀ j < K, p.ε < loss D ((step D η)^[j] 0)) :
    (stoppedStep D η)^[K] 0 = (step D η)^[K] 0 :=
  stopped_from D η K 0 hn

lemma stopped_shift {p : Params} (D : Data p) (η : ℝ) {u : Point p}
    (hu : ∀ i, ⟪u, signed D i⟫ = 0) (K : ℕ) (w : Point p) :
    loss D ((stoppedStep D η)^[K] (u + w)) = loss D ((stoppedStep D η)^[K] w) := by
  have hl (x : Point p) : loss D (u + x) = loss D x := by
    simp only [loss, inner_add_left, hu, zero_add]
  have hg (x : Point p) : gradient D (u + x) = gradient D x := by
    simp only [gradient, inner_add_left, hu, zero_add]
  have hs (x : Point p) : stoppedStep D η (u + x) = u + stoppedStep D η x := by
    unfold stoppedStep step
    rw [hl, hg]
    split_ifs <;> abel
  have hi : (stoppedStep D η)^[K] (u + w) = u + (stoppedStep D η)^[K] w := by
    induction K with
    | zero => rfl
    | succ K ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hs]
  rw [hi, hl]

lemma spare_of_factor {p : Params} (D : Data p) {T : Type*} [Fintype T] (g : Fin p.n → T)
    (f : T → Point p) (hT : Fintype.card T < p.n) (h : ∀ i, signed D i = f (g i)) : Spare D := by
  let K := Submodule.span ℝ (Set.range f)
  have hK : Module.finrank ℝ K < p.n := (finrank_range_le_card (R := ℝ) f).trans_lt hT
  have hsum := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Kᗮ) (by
    intro hb
    rw [hb, finrank_bot] at hsum
    omega)
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v0)],
    fun i => ?_⟩
  rw [real_inner_smul_left, h, Submodule.inner_left_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self (g i))) hv, mul_zero]

end LongTails.Proofs.SeparableLogisticExecution
