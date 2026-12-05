import LongTails.Proofs.SeparableLogisticIsotonic.CalendarInverse
import FixedPointTheorems.brouwer
import Mathlib.Topology.Maps.Proper.Basic

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarShooting
open Set Function Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma shoot (T : ℕ) (o : ℕ → E) (radius : ℕ → ℝ) (positive : 0 ≤ radius 0)
    (terminal : radius T = 0)
    (F : closedBall (o 0) (radius 0) → E → E)
    (cont : Continuous (fun p : closedBall (o 0) (radius 0) × E => F p.1 p.2))
    (firstStep : ∀ x, F x 0 = x.val)
    (existsShadow : ∀ x, ∃ v, ∀ k ≤ T, dist ((F x)^[k] v) (o k) ≤ radius k)
    (localInj : ∀ x k, k < T → InjOn (F x) (closedBall (o k) (radius k))) :
    ∃ x, ∀ k ≤ T, dist ((F x)^[k+1] 0) (o k) ≤ radius k := by
  classical
  let B := closedBall (o 0) (radius 0)
  let lag (x v : B) := ∀ k ≤ T, dist ((F x)^[k] v.val) (o k) ≤ radius k
  have ex (x : B) : ∃ v : B, lag x v := by
    obtain ⟨v,h⟩ := existsShadow x
    exact ⟨⟨v,by change dist v (o 0) ≤ radius 0; simpa using h 0 (Nat.zero_le T)⟩,h⟩
  choose g hg using ex
  have unique (x v : B) (h : lag x v) : v = g x := by
    have equal : ∀ k ≤ T, (F x)^[k] v.val = (F x)^[k] (g x).val := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self =>
        have a := h T le_rfl
        have b := hg x T le_rfl
        rw [terminal,dist_le_zero] at a b
        exact a.trans b.symm
      | of_succ k small ih =>
        apply localInj x k small (h k small.le) (hg x k small.le)
        simpa only [iterate_succ_apply'] using ih
    exact Subtype.ext (by simpa using equal 0 (Nat.zero_le T))
  have iter (k : ℕ) : Continuous (fun p : B × B => (F p.1)^[k] p.2.val) := by
    induction k with
    | zero => exact continuous_subtype_val.comp continuous_snd
    | succ k ih =>
      rw [show (fun p : B × B => (F p.1)^[k+1] p.2.val) = (fun p => F p.1 p.2) ∘ (fun p : B × B => (p.1,(F p.1)^[k] p.2.val)) by funext p; exact iterate_succ_apply' ..]; exact cont.comp (continuous_fst.prodMk ih)
  have closed : IsClosed {p : B × B | lag p.1 p.2} := by
    change IsClosed {p : B × B | ∀ k, ∀ _ : k ≤ T, dist ((F p.1)^[k] p.2.val) (o k) ≤ radius k}
    simp only [ofPred_forall]
    exact isClosed_iInter (fun k => isClosed_iInter (fun _ => isClosed_le ((iter k).dist continuous_const) continuous_const))
  have ident : g.graph = {p : B × B | lag p.1 p.2} := by
    ext ⟨x,v⟩
    change g x = v ↔ lag x v
    exact ⟨fun e => e ▸ hg x, fun h => (unique x v h).symm⟩
  have compact : IsCompact B := isCompact_closedBall ..
  let : CompactSpace B := isCompact_iff_compactSpace.mp compact
  have gc : Continuous g := continuous_of_isClosed_graph (ident ▸ closed)
  obtain ⟨x,fixed⟩ := brouwer_fixed_point B (convex_closedBall ..) compact
    ⟨o 0,mem_closedBall_self positive⟩ (⟨g,gc⟩ : C(B,B))
  change g x = x at fixed
  refine ⟨x,fun k hk => ?_⟩
  rw [iterate_succ_apply,firstStep]
  simpa only [fixed] using hg x k hk

end LongTails.Proofs.SeparableLogisticIsotonic.CalendarShooting
