import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Set

lemma trim_up {g : ℝ → ℝ} {l r α β : ℝ} (lr : l ≤ r) (gc : ContinuousOn g (Icc l r))
    (αβ : α ≤ β) (left : g l ≤ α) (right : β ≤ g r) :
    ∃ l' r', l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ (∀ x ∈ Icc l' r', g x ∈ Icc α β) ∧
      g l' = α ∧ g r' = β := by
  have compact (t : ℝ) (s : ℝ) (hs : s ≤ r) : IsCompact (Icc l s ∩ g ⁻¹' {t}) :=
    isCompact_Icc.of_isClosed_subset
      ((gc.mono (Icc_subset_Icc_right hs)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, gx⟩ := intermediate_value_Icc lr gc ⟨left.trans αβ, right⟩
  obtain ⟨r', ⟨⟨r1, r2⟩, gr⟩, first⟩ := (compact β r le_rfl).exists_isLeast ⟨x, hx, gx⟩
  have gr' : g r' = β := gr
  obtain ⟨y, hy, gy⟩ := intermediate_value_Icc r1 (gc.mono (Icc_subset_Icc_right r2))
    ⟨left, αβ.trans gr'.ge⟩
  obtain ⟨l', ⟨⟨l1, l2⟩, gl⟩, last⟩ := (compact α r' r2).exists_isGreatest ⟨y, hy, gy⟩
  have gl' : g l' = α := gl
  refine ⟨l', r', l1, l2, r2, ?_, gl', gr'⟩
  rintro z ⟨z1, z2⟩
  have zc : ContinuousOn g (Icc l' z) := gc.mono (Icc_subset_Icc l1 (z2.trans r2))
  have wc : ContinuousOn g (Icc z r') := gc.mono (Icc_subset_Icc (l1.trans z1) r2)
  constructor
  · by_contra! bad
    obtain ⟨t, ht, gt⟩ := intermediate_value_Icc z2 wc ⟨bad.le, αβ.trans gr'.ge⟩
    have e : t = l' := le_antisymm (last ⟨⟨(l1.trans z1).trans ht.1, ht.2⟩, gt⟩) (z1.trans ht.1)
    have : z = l' := le_antisymm (ht.1.trans e.le) z1
    rw [this, gl'] at bad
    exact lt_irrefl _ bad
  · by_contra! bad
    obtain ⟨t, ht, gt⟩ := intermediate_value_Icc z1 zc ⟨gl'.le.trans αβ, bad.le⟩
    have e : t = r' := le_antisymm (ht.2.trans z2) (first ⟨⟨l1.trans ht.1, (ht.2.trans z2).trans r2⟩, gt⟩)
    have : z = r' := le_antisymm z2 (e.ge.trans ht.2)
    rw [this, gr'] at bad
    exact lt_irrefl _ bad

structure Crossing (g : ℝ → ℝ) (l r α β : ℝ) : Prop where
  order : l ≤ r
  inside : ∀ x ∈ Icc l r, g x ∈ Icc α β
  ends : (g l = α ∧ g r = β) ∨ (g l = β ∧ g r = α)

lemma trim {g : ℝ → ℝ} {l r α β : ℝ} (lr : l ≤ r) (gc : ContinuousOn g (Icc l r)) (αβ : α ≤ β)
    (ends : (g l ≤ α ∧ β ≤ g r) ∨ (β ≤ g l ∧ g r ≤ α)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Crossing g l' r' α β := by
  rcases ends with ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨l', r', a, b, c, h, u, v⟩ := trim_up lr gc αβ p q
    exact ⟨l', r', Icc_subset_Icc a c, b, h, Or.inl ⟨u, v⟩⟩
  · obtain ⟨l', r', a, b, c, h, u, v⟩ := trim_up lr gc.neg (neg_le_neg αβ)
      (neg_le_neg p) (neg_le_neg q)
    exact ⟨l', r', Icc_subset_Icc a c, b,
      fun x hx => ⟨neg_le_neg_iff.mp (h x hx).2, neg_le_neg_iff.mp (h x hx).1⟩,
      Or.inr ⟨neg_inj.mp u, neg_inj.mp v⟩⟩

end LongTails.Proofs.SeparableLogisticPairRuns
