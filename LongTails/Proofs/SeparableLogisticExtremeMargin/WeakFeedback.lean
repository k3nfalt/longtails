import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Feedback
variable {E : Type*} [MetricSpace E] {m : ℕ}

lemma powers (f : E → E) (d : Fin m → E → E → ℝ) {K δ : ℝ}
    (hk : 0 ≤ K) (hδ : δ ∈ Set.Icc 0 1)
    (hl : ∀ i x y,d i x y ≤ dist x y)
    (hu : ∀ x y r,0 ≤ r → (∀ i,d i x y ≤ r) → dist x y ≤ r)
    (hs : ∀ i x y a,0 ≤ a → (∀ j : Fin m,j.val < i.val → d j x y ≤ a) →
      d i (f x) (f y) ≤ K*a+δ*dist x y)
    (s : ℕ) (x y : E) :
    dist (f^[s] x) (f^[s] y) ≤ (K+1)^s*dist x y ∧
    ∀ i : Fin m,i.val<s → d i (f^[s] x) (f^[s] y) ≤ (s:ℝ)*δ*(K+1)^s*dist x y := by
  have hp : 0 ≤ K+1 := by linarith
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let B := (K+1)^s*dist x y
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hb : dist (f^[s] x) (f^[s] y) ≤ B := ih.1
    constructor
    · apply hu _ _ _ (by positivity)
      intro i
      have q := hs i (f^[s] x) (f^[s] y) B hB fun j _ => (hl ..).trans hb
      apply q.trans
      have he := (mul_le_mul_of_nonneg_left hb hδ.1).trans
        ((mul_le_mul_of_nonneg_right hδ.2 hB).trans (le_of_eq (one_mul B)))
      rw [pow_succ]; dsimp only [B] at he ⊢
      linarith only [he]
    · intro i hi
      have hb' : 0 ≤ (s:ℝ)*δ*B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.1) hB
      have z := hs i (f^[s] x) (f^[s] y) _ hb' fun j hj => by
        simpa only [B,mul_assoc] using ih.2 j (by omega)
      apply z.trans
      have he := mul_le_mul_of_nonneg_left hb hδ.1
      have h₁ : K*(s:ℝ)+1 ≤ ((s:ℝ)+1)*(K+1) := by linarith [Nat.cast_nonneg (α:=ℝ) s]
      have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hδ.1 hB)
      rw [Nat.cast_succ,pow_succ]
      dsimp only [B] at he h₂ ⊢
      linarith only [he,h₂]

lemma fixed [CompleteSpace E] [Nonempty E] (f : E → E) (d : Fin m → E → E → ℝ) {K δ : ℝ}
    (hk : 0 ≤ K) (hδ : δ ∈ Set.Icc 0 1)
    (hl : ∀ i x y,d i x y ≤ dist x y)
    (hu : ∀ x y r,0 ≤ r → (∀ i,d i x y ≤ r) → dist x y ≤ r)
    (hs : ∀ i x y a,0 ≤ a → (∀ j : Fin m,j.val < i.val → d j x y ≤ a) →
      d i (f x) (f y) ≤ K*a+δ*dist x y)
    (hsmall : (m:ℝ)*δ*(K+1)^m ≤ 1/2) : ∃ u,f u=u := by
  have hc : ContractingWith (1/2) (f^[m]) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply hu _ _ _ (by positivity)
    intro i
    have H := (powers f d hk hδ hl hu hs m x y).2 i i.isLt
    apply H.trans
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using mul_le_mul_of_nonneg_right hsmall (dist_nonneg (x:=x) (y:=y))
  exact ⟨_,hc.isFixedPt_fixedPoint_iterate⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.Feedback
