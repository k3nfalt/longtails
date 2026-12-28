import LongTails.Proofs.PrecisionRate

open MeasureTheory
open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

variable {p : Params} (m : Model p)

def Votes (t e : ℕ) : State (Space p.d) → Prop
  | .done x => ‖gradient m.f x‖ ≤ p.ε
  | .active s n =>
    n ≤ p.k ∧ ∃ i a, a ≤ e ∧ Inv m i a s ∧ t ≤ i + 2 * (e - a) + n ∧
      (3 * p.ε / 4 < ‖m.g (point p s)‖ → n ≤ e - a ∧ t + n ≤ i + 2 * (e - a))

lemma vote_step (t e b : ℕ) (s : State (Space p.d)) (v : ℝ × Space p.d)
    (hi : Votes m t e s) (hb : e + b ≤ p.k)
    (hc : b = 0 → accurate p m.f m.g (output p s) v) :
    Votes m (t + 1) (e + b) (update p s v) := by
  cases s with
  | done x => exact hi
  | active c n =>
    obtain ⟨hn, i, a, ha, hin, ht, hbad⟩ := hi
    have hv : b = 0 → v.2 = m.g (point p c) := fun h => (hc h).2
    simp only [update]
    split
    · rename_i hsmall
      have hpay (h : 3 * p.ε / 4 < ‖m.g (point p c)‖) : 0 < b := by
        by_contra! h0
        rw [hv (by omega)] at hsmall
        exact not_lt_of_ge hsmall h
      split
      · rename_i hk
        have hg : ‖m.g (point p c)‖ ≤ 3 * p.ε / 4 := by
          by_contra! h
          have := hpay h
          have := (hbad h).1
          omega
        change ‖gradient m.f (point p c)‖ ≤ p.ε
        have hh := norm_sub_le (m.g (point p c)) (m.g (point p c) - gradient m.f (point p c))
        rw [sub_sub_cancel] at hh
        linarith [m.err (point p c), m.he]
      · rename_i hn'
        refine ⟨by omega, i, a, by omega, hin, by omega, fun h => ?_⟩
        have := hpay h
        obtain ⟨_, _⟩ := hbad h
        omega
    · rename_i hlarge
      split
      · rename_i hn'
        refine ⟨by omega, i, a, by omega, hin, ?_, fun h => ?_⟩
        · by_cases h : b = 0
          · rw [hv h] at hlarge
            have := (hbad (lt_of_not_ge hlarge)).2
            omega
          · omega
        · obtain ⟨_, _⟩ := hbad h
          omega
      · rename_i hn'
        refine ⟨Nat.zero_le _, i + 1, a + b, by omega,
          inv_step m i a b c v hin (by omega) (lt_of_not_ge hlarge) hc, by omega, ?_⟩
        intro _
        omega

lemma vote_end (t e : ℕ) (s : State (Space p.d)) (hi : Votes m t e s)
    (he : e ≤ p.k) (ht : limit p ≤ t) : ‖gradient m.f (output p s)‖ ≤ p.ε := by
  cases s with
  | done x => exact hi
  | active c n =>
    obtain ⟨hn, i, a, ha, hin, hc, _⟩ := hi
    have hh := inv_time m i a c (by omega) hin
    have hle : (t : ℝ) ≤ i + 3 * (p.k : ℝ) := by
      exact_mod_cast (show t ≤ i + 3 * p.k by omega)
    exact False.elim (by linarith)

lemma execution_accuracy (p : Params) (f : Space p.d → ℝ)
    (O : Oracle (Space p.d) (ℝ × Space p.d)) (hp : spec.valid p) (ho : spec.admissible p f O)
    (K : ℕ) (hK : limit p ≤ K) (ξ : (j : ℕ) → O.Seed j) :
    ‖gradient f (execute O (algorithm p) (fun _ => K) () ξ)‖ ≤ p.ε := by
  classical
  obtain ⟨hg, hlip, ⟨l, hl, hgap⟩, g, hgerr, herrors⟩ := ho
  let m : Model p := ⟨f, g, l, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hg, hlip, hgerr, hl, hgap⟩
  let step := fun sh : State (Space p.d) × List ((Fin 1 × Space p.d) × (ℝ × Space p.d)) =>
    let q := (0, output p sh.1)
    let r := O.answer sh.2 q (ξ sh.2.length)
    (update p sh.1 r, sh.2 ++ [(q, r)])
  let run := fun t => step^[t] (.active (initial p) 0, [])
  have hs (t : ℕ) : run (t + 1) = step (run t) := Function.iterate_succ_apply' _ _ _
  have hi (t : ℕ) : Reachable O (run t).2 ∧
      Votes m t (errors (accurate p f g) (run t).2) (run t).1 := by
    induction t with
    | zero => exact ⟨.nil, ⟨Nat.zero_le _, 0, 0, le_rfl, init_inv m, by simp, by simp⟩⟩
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
      change Votes m t (errors (accurate p f g) h) s at hinv
      rw [hs]
      refine ⟨hnew, ?_⟩
      change Votes m (t + 1) (errors (accurate p f g) (h ++ [(q, r)])) (update p s r)
      rw [her]
      exact vote_step m t _ b s r hinv hlim hclean
  erw [execute_indexed O (algorithm p) K () ξ]
  exact vote_end m K _ _ (hi K).2 (herrors _ (hi K).1) hK

end

end LongTails.Proofs.PrecisionRecovery
