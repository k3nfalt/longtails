import LongTails.Proofs.BatchedOrderStage

open OracleTemplate QueryPlan Finset
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSearch LongTails.Algorithms.BatchedOrderGrid
open LongTails.Algorithms.BatchedOrderFrame LongTails.Algorithms.BatchedOrderTournament

namespace LongTails.Proofs.BatchedOrderOptimization

open BatchedOrderPlan BatchedOrderWindow BatchedOrderStage

lemma select_bound {p : Params} {s J K : ℕ} [NeZero K] (c : Config p s) {γ : ℝ} (hγ : 0 ≤ γ)
    (f : Point p → ℝ) (a : State p) (ha : a.2.length = K) (u : Ball p)
    (h : Follows (Valid (J := J) c γ f) (select K a) u) (z : Ball p) (hz : z ∈ a.2) :
    f u.val ≤ f z.val + 4*γ*p.R := by
  let pts := fun i : Fin K => a.2.getD i.val (feasible p 0)
  let τ := 2*γ*p.R
  have hτ : 0 ≤ τ := mul_nonneg (mul_nonneg (by norm_num) hγ) p.R.coe_nonneg
  have hdist (i j : Fin K) : γ*dist (pts i) (pts j) ≤ τ := by
    rw [Subtype.dist_eq,dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (diam (pts i).property (pts j).property) hγ).trans_eq (by ring)
  obtain ⟨wins,hw,rfl⟩ := (follows_map _ _).mp h
  have hd := BatchedOrderFrame.matrix_valid _ _ _ wins (follows_order c γ f _ hw)
  have hcmp (i j : Fin K) (hij : f (pts i).val+τ < f (pts j).val) :
      wins i j = true ∧ wins j i = false := by
    have hne : i ≠ j := fun h => by subst j; linarith
    have h₁ := hd.2 i j hne
    have h₂ := hd.2 j i hne.symm
    change BatchedOrderVote.valid (f (pts i).val) (f (pts j).val) (γ*dist (pts i) (pts j)) (wins i j) at h₁
    change BatchedOrderVote.valid (f (pts j).val) (f (pts i).val) (γ*dist (pts j) (pts i)) (wins j i) at h₂
    constructor
    · cases hb : wins i j <;> simp only [hb,BatchedOrderVote.valid,Bool.false_eq_true,↓reduceIte] at h₁ ⊢;
        linarith [hdist i j]
    · cases hb : wins j i <;> simp only [hb,BatchedOrderVote.valid,Bool.false_eq_true,↓reduceIte] at h₂ ⊢;
        linarith [hdist j i]
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
  let t : Fin K := ⟨i,ha ▸ hi⟩
  have ht : pts t = z := (List.getD_eq_getElem _ _ hi).trans he
  have hwin := BatchedOrderTournament.winner_bound wins (fun i => f (pts i).val) hτ hd.1 hcmp t
  rw [ht] at hwin
  exact hwin.trans_eq (by dsimp [τ]; ring)

lemma net_bound {p : Params} {s J K : ℕ} [NeZero s] [NeZero K] (c : Config p s) (γ : ℝ)
    (ht : Tuned J c γ) (f : Point p → ℝ) (hf : ConvexOn ℝ (Metric.closedBall 0 p.R) f)
    (hL : ∀ x y : Ball p, |f x.val-f y.val| ≤ p.L*dist x y) (u : Ball p)
    (hrun : Follows (Valid (J := J) c γ f) (plan (K := K) c) u)
    (hmesh : ∀ x ∈ c.mesh, ‖x‖ ≤ p.R) (H : ℕ) (hK : K = (p.d+1)*H)
    (hcard : c.mesh.card < 2^H) (x : Point p) (hx : x ∈ c.mesh) :
    f u.val ≤ f x + p.ε/2 + 4*γ*p.R := by
  obtain ⟨last,hs,hsel⟩ := (follows_bind _ _).mp hrun
  obtain ⟨w,hw₀,hwK,hw⟩ := BatchedOrderCuts.iterate_trace _ _ K _ _ hs
  have hsub (i : ℕ) (hi : i ≤ K) : (w i).1 ⊆ c.mesh := by
    induction i with
    | zero => simp [hw₀]
    | succ i ih =>
      have h := ih (by omega)
      have hd := stage_data c γ ht f hf hL _ _ (fun x hx => hmesh x (h hx)) (hw i (by omega))
      exact hd.2.1.trans h
  have hstep (i : ℕ) (hi : i < K) :=
    stage_data c γ ht f hf hL _ _ (fun x hx => hmesh x (hsub i hi.le hx)) (hw i hi)
  have hempty : (w K).1 = ∅ := by
    apply card_eq_zero.mp
    rw [hK]
    apply BatchedOrderCuts.empty_after (fun i => (w i).1.card) (Nat.succ_pos _) (by simpa [hw₀] using hcard)
    intro i hi
    have h := hstep i (hK ▸ hi)
    exact ⟨card_le_card h.2.1,h.2.2.1⟩
  have hinv (i : ℕ) (hi : i ≤ K) : (w i).2.length = i ∧
      (x ∈ (w i).1 ∨ ∃ z ∈ (w i).2, f z.val ≤ f x + p.ε/2) := by
    induction i with
    | zero => simp [hw₀,hx]
    | succ i ih =>
      obtain ⟨hlen,hprev⟩ := ih (by omega)
      have hd := hstep i (by omega)
      let z := feasible p (center (w i).1)
      change (w (i+1)).2 = z :: (w i).2 ∧ _ at hd
      rw [hd.1,List.length_cons,hlen]
      refine ⟨rfl,?_⟩
      rcases hprev with hprev | ⟨u,hu,hfu⟩
      · by_cases h : f z.val ≤ f x+p.ε/2
        · exact Or.inr ⟨z,List.mem_cons_self,h⟩
        · exact Or.inl (hd.2.2.2 x hprev (lt_of_not_ge h))
      · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,hfu⟩
  obtain ⟨hlen,hdone⟩ := hinv K le_rfl
  rw [hempty] at hdone
  obtain ⟨z,hz,hgood⟩ := hdone.resolve_left (notMem_empty x)
  rw [hwK] at hz hlen
  exact (select_bound c ht.γpos.le f last hlen u hsel z hz).trans (by linarith)

end LongTails.Proofs.BatchedOrderOptimization
