import LongTails.Proofs.CoarseValueWalk
import LongTails.Proofs.CoarseValueBudget

open MeasureTheory OracleTemplate
open LongTails.Setups.CoarseValueStationarity LongTails.Algorithms.CoarseValueSearch
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space Reachable errors)
open LongTails.Proofs.CoarseValueLedger LongTails.Proofs.CoarseValueBudget
open LongTails.Proofs.CoarseValueProgress

namespace LongTails.Proofs.CoarseValueExecution

lemma cutoff (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)
    (hp : spec.valid p) (hgap : ∀ z, f p.x0 - f z ≤ p.Δ)
    (t e : ℕ) (s : State (Space p.d)) (hi : Inv p f g t e s) (hb : e ≤ p.k)
    (ht : 100000 * (1 + p.L * p.Δ / p.ε ^ 2 +
      p.k * (1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε)) ≤ (t : ℝ)) :
    ‖gradient f (output p s)‖ ≤ p.ε := by
  have hm := (overhead hp).trans_le ht
  obtain ⟨hs, hc, _⟩ := costs p
  have he : (e : ℝ) ≤ p.k := by exact_mod_cast hb
  have her := mul_le_mul_of_nonneg_left he (show 0 ≤ charge p + 2 by linarith)
  have hstop (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) (ha : Base p f a ps x)
      (b : ℕ) (z : ℝ) (hz : z ≤ span p + p.k) (hh : time p (score p f a ps x) t e b z) :
      False := by
    unfold time at hh
    linarith [score_bound hp f a ha.2.1 hgap ps x,
      mul_nonneg (show 0 ≤ charge p by linarith) (Nat.cast_nonneg b)]
  cases s with
  | done y => exact hi
  | anchor vs =>
    obtain ⟨_, h, _⟩ := hi
    have h' : (t : ℝ) ≤ 2 * p.k := by exact_mod_cast h
    obtain ⟨hL, he', hd, _⟩ := hp
    exfalso
    linarith [mul_nonneg (show 0 ≤ charge p + 2 by linarith) (Nat.cast_nonneg p.k),
      show 0 ≤ p.L * p.Δ / p.ε ^ 2 by positivity, Nat.cast_nonneg (α := ℝ) p.k]
  | check a ps x vs =>
    obtain ⟨ha, hlen, b, _, hh⟩ := hi
    have hv : (vs.length : ℝ) ≤ 2 * width p := by exact_mod_cast hlen
    exfalso
    apply hstop a ps x ha b _ _ hh
    unfold span
    linarith [Nat.cast_nonneg (α := ℝ) (size p), Nat.cast_nonneg (α := ℝ) p.k]
  | walk a ps x y i v =>
    obtain ⟨ha, hi, hv, _, b, c, _, _, hh⟩ := hi
    have hv' : (v : ℝ) ≤ p.k := by exact_mod_cast hv
    have hi' : (i : ℝ) < size p := by exact_mod_cast hi
    exfalso
    apply hstop a ps x ha (b + c) _ _ hh
    unfold span vote
    split <;> linarith [Nat.cast_nonneg (α := ℝ) v]

lemma execution_accuracy (p : Params) (f : Space p.d → ℝ)
    (O : Oracle (Space p.d) (ℝ × Space p.d)) (hp : spec.valid p) (ho : spec.admissible p f O)
    (K : ℕ) (hK : 100000 * (1 + p.L * p.Δ / p.ε ^ 2 +
      p.k * (1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε)) ≤ (K : ℝ))
    (ξ : (j : ℕ) → O.Seed j) :
    ‖gradient f (execute O (algorithm p) (fun _ => K) () ξ)‖ ≤ p.ε := by
  classical
  obtain ⟨hg, hlip, ⟨l, hl, hd⟩, g, hgerr, herrors⟩ := ho
  have hgap (z) : f p.x0 - f z ≤ p.Δ := by linarith [hl z]
  let step := fun sh : State (Space p.d) × List ((Fin 1 × Space p.d) × (ℝ × Space p.d)) =>
    let q := (0, output p sh.1)
    let r := O.answer sh.2 q (ξ sh.2.length)
    (advance p sh.1 r, sh.2 ++ [(q, r)])
  let run := fun t => step^[t] (.anchor [], [])
  have hs (t : ℕ) : run (t + 1) = step (run t) := Function.iterate_succ_apply' _ _ _
  have hi (t : ℕ) : Reachable O (run t).2 ∧
      Inv p f g t (errors (accurate p f g) (run t).2) (run t).1 := by
    induction t with
    | zero => exact ⟨.nil, by simp [run, CoarseValueProgress.Inv, CorruptedFirstOrderEstimates.valueErrors]⟩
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
      | anchor vs => exact anchor_step p f g vs r t _ b hlim hclean hinv
      | check a ps x vs => exact check_step p f g a ps x vs r t _ b hclean hinv
      | done y => exact hinv
      | walk a ps x y i v =>
        exact walk_step hp hg hlip hgap hgerr a ps x y i v r t _ b hlim hclean hinv
  erw [execute_indexed O (algorithm p) K () ξ]
  exact cutoff p f g hp hgap K _ _ (hi K).2 (herrors _ (hi K).1) hK

end LongTails.Proofs.CoarseValueExecution
