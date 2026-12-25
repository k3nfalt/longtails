import LongTails.Proofs.PrecisionBudget
import LongTails.Proofs.Execution

open OracleTemplate LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space errors Reachable)
open LongTails.Algorithms.PrecisionDescent

namespace LongTails.Proofs.PrecisionLedger

lemma execution_accuracy (p : Params) (f : Space p.d → ℝ)
    (O : Oracle (Space p.d) (ℝ × Space p.d)) (hp : spec.valid p) (ho : spec.admissible p f O)
    (K : ℕ) (hK : 16384 * (1 + p.L*p.Δ/p.ε^2 +
      p.k*(1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε)) ≤ K)
    (ξ : (j : ℕ) → O.Seed j) :
    ‖gradient f (execute O (algorithm p) (fun _ => K) () ξ)‖ ≤ p.ε := by
  classical
  obtain ⟨hg, hlip, hgap, g, hgerr, herrors⟩ := ho
  have hL : 0 < p.L := hp.2.1
  have he : 0 < p.ε := hp.2.2.1
  let step := fun sh : State (Space p.d) × List ((Fin 1 × Space p.d) × (ℝ × Space p.d)) =>
    let q := (0, output p sh.1)
    let r := O.answer sh.2 q (ξ sh.2.length)
    (advance p sh.1 r, sh.2 ++ [(q, r)])
  let run := fun t => step^[t] (.init [], [])
  have hs (t : ℕ) : run (t + 1) = step (run t) := Function.iterate_succ_apply' _ _ _
  have hi (t : ℕ) : Reachable O (run t).2 ∧
      Inv p f g t (errors (accurate p f g) (run t).2) (run t).1 := by
    induction t with
    | zero => exact ⟨.nil, by simp [run, Inv, errors, CorruptedFirstOrderEstimates.valueErrors]⟩
    | succ t ih =>
      obtain ⟨hreach, hinv⟩ := ih
      let s := (run t).1
      let h := (run t).2
      let q : Fin 1 × Space p.d := (0, output p s)
      let r := O.answer h q (ξ h.length)
      let b : ℕ := if accurate p f g (output p s) r then 0 else 1
      have hnew : Reachable O (h ++ [(q, r)]) := hreach.snoc q (ξ h.length)
      have her : errors (accurate p f g) (h ++ [(q, r)]) = errors (accurate p f g) h + b := by
        simp only [errors, List.filter_append, List.length_append]
        by_cases hclean : accurate p f g (output p s) r <;> simp [q, b, hclean]
      have hlim := herrors _ hnew
      rw [her] at hlim
      have hclean : b = 0 → accurate p f g (output p s) r := by
        simp [b]
      change Inv p f g t (errors (accurate p f g) h) s at hinv
      rw [hs]
      refine ⟨hnew, ?_⟩
      change Inv p f g (t + 1) (errors (accurate p f g) (h ++ [(q, r)])) (advance p s r)
      rw [her]
      generalize hst : s = st at hinv hclean ⊢
      cases st with
      | init vs => exact init_step p f g vs hlim hclean hinv
      | done x => exact hinv
      | check a ps x vs => exact check_step p f g a ps x vs hclean hinv
      | run a ps y n v =>
        exact run_step p f g hL he hg hlip hgap hgerr a ps y hlim hclean hinv
  erw [execute_indexed O (algorithm p) K () ξ]
  have hΔ : 0 ≤ p.Δ := by
    obtain ⟨l,hl,h⟩ := hgap
    linarith [hl p.x0]
  by_contra hf
  have ht := time_bound p f g K _ _ hL he hΔ hgap (hi K).2 (herrors _ (hi K).1) hf
  exact (not_lt_of_ge (hK.trans ht)) (simplify p hL he hΔ hp.1)

end LongTails.Proofs.PrecisionLedger
