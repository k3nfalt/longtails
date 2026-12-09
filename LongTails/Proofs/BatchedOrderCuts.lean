import LongTails.Algorithms.BatchedOrderSearch
import LongTails.Proofs.BatchedOrderCenterpoint
import LongTails.Proofs.BatchedOrderPlan

open OracleTemplate QueryPlan Finset
open scoped RealInnerProductSpace
open LongTails.Algorithms.BatchedOrderSearch

namespace LongTails.Proofs.BatchedOrderCuts

lemma center_spec {d : ℕ} (S : Finset (ComparisonOrth.Pt d)) (hs : S.Nonempty) : Center S (center S) := by
  have h : ∃ x, Center S x := by simpa [Center] using BatchedOrderCenterpoint.exists_center S hs
  simpa [center,h] using h.choose_spec

lemma center_mem {d : ℕ} (S : Finset (ComparisonOrth.Pt d)) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x ∈ S, ‖x‖ ≤ R) : ‖center S‖ ≤ R := by
  classical
  by_cases hn : S.Nonempty
  · have hu := center_spec S hn S (fun _ h => h) (by simp)
    have hsub : (S : Set (ComparisonOrth.Pt d)) ⊆ Metric.closedBall 0 R := fun x hx => by simpa using hs x hx
    simpa using convexHull_min hsub (convex_closedBall (0 : ComparisonOrth.Pt d) R) hu
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hno : ¬ ∃ x, Center S x := by
      rintro ⟨x,hx⟩
      have := hx S (fun _ h => h) (by simp)
      simp [he] at this
    simpa [center,hno] using hR

lemma cut_count {d : ℕ} (S : Finset (ComparisonOrth.Pt d)) (r : ComparisonOrth.Pt d) :
    S.card ≤ (d+1)*(S.card - (cut S (center S) r).card) := by
  classical
  by_cases hS : S.Nonempty
  · let z := center S
    let T := cut S z r
    have ht : T ⊆ S := filter_subset _ _
    have hhalf : (T : Set (ComparisonOrth.Pt d)) ⊆ {x | ⟪r,x⟫ < ⟪r,z⟫} := by
      intro x hx
      have h := (mem_filter.mp hx).2
      simpa [inner_sub_right,sub_neg] using h
    have hnot : ¬ (S \ T).card ≤ (S.card - 1)/(d+1) := by
      intro h
      have hz := center_spec S hS T ht h
      have hc : Convex ℝ {x : ComparisonOrth.Pt d | ⟪r,x⟫ < ⟪r,z⟫} :=
        convex_halfSpace_lt (innerSL ℝ r).toLinearMap.isLinear _
      exact (lt_irrefl ⟪r,z⟫) (convexHull_min hhalf hc hz)
    rw [card_sdiff_of_subset ht] at hnot
    have hdiv := (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mp (lt_of_not_ge hnot)
    rw [Nat.mul_comm] at hdiv
    exact Nat.le_of_pred_lt hdiv
  · simp [not_nonempty_iff_eq_empty.mp hS]

lemma iterate_trace {Q R U : Type} (valid : Q → R → Prop) {c : ℕ} (step : U → QueryPlan Q R U c)
    (n : ℕ) (u v : U) (h : BatchedOrderPlan.Follows valid (ComparisonOrth.iteratePlan c n step u) v) :
    ∃ w : ℕ → U, w 0 = u ∧ w n = v ∧ ∀ i < n, BatchedOrderPlan.Follows valid (step (w i)) (w (i+1)) := by
  induction n generalizing u v with
  | zero => cases h; exact ⟨fun _ => u,rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,hr⟩ := (BatchedOrderPlan.follows_bind _ _).mp h
    obtain ⟨w,hw,hw',ht⟩ := ih _ _ hr
    refine ⟨(fun i => Nat.casesOn i u w),rfl,hw',?_⟩
    rintro (_ | i) hi
    · simpa [hw] using hz
    · exact ht i (by omega)

lemma empty_after (N : ℕ → ℕ) {D k : ℕ} (hD : 0 < D) (h0 : N 0 < 2^k)
    (hstep : ∀ i < D*k, N (i+1) ≤ N i ∧ N i ≤ D*(N i-N (i+1))) : N (D*k) = 0 := by
  have hblock (t l : ℕ) (h : t+l ≤ D*k) :
      N (t+l) ≤ N t ∧ l*N (t+l) ≤ D*(N t - N (t+l)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      obtain ⟨hle,hs⟩ := ih (by omega)
      obtain ⟨hle',hs'⟩ := hstep (t+l) (by omega)
      have he : N t - N (t+(l+1)) = (N t - N (t+l)) + (N (t+l) - N (t+l+1)) := by rw [← Nat.add_assoc]; omega
      refine ⟨hle'.trans hle,?_⟩
      rw [he,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add ((Nat.mul_le_mul_left _ hle').trans hs) (hle'.trans hs')
  have hpow (j : ℕ) (hj : j ≤ k) : 2^j*N (D*j) ≤ N 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ⟨hl,hs⟩ := hblock (D*j) D (by simpa [Nat.mul_succ] using Nat.mul_le_mul_left D hj)
      have hd := Nat.le_of_mul_le_mul_left hs hD
      have hh : 2*N (D*(j+1)) ≤ N (D*j) := by rw [Nat.mul_succ]; omega
      calc
        _ = 2^j * (2*N (D*(j+1))) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ hh).trans (ih (by omega))
  have he := hpow k le_rfl
  by_contra! hn
  have hb := Nat.mul_le_mul_left (2^k) (Nat.one_le_iff_ne_zero.mpr hn)
  omega

end LongTails.Proofs.BatchedOrderCuts
