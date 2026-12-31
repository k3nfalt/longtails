import LongTails.Proofs.PowerMarginOrbitFund

open Finset Real

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  {X Y : Set (ι → α)} {B : ℝ} {f g : (ι → α) → ℝ}

omit [Nonempty α] in
lemma Fund.restrict (h : Fund B X f) (he : Y ⊆ X) : Fund B Y f := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg,fun x hx => h x (he hx)⟩

lemma Fund.reveal {J : Type} [Fintype J] (S : Finset ι) (l : ι → α → J)
    (p : J → ℝ) (hp : ∀ j, 0 < p j) (ht : ∑ j, p j = 1)
    (hf : ∀ Y ⊆ X, (∀ a ∈ Y, ∀ b ∈ Y, ∀ i ∈ S, l i (a i) = l i (b i)) → Fund B Y f)
    (he : ∀ x ∈ X, g x ≤ f x + ∑ i ∈ S, 2*log (p (l i (x i)))) :
    Fund B X g := by
  induction S using Finset.induction_on generalizing X g with
  | empty =>
    refine (hf _ (Set.Subset.refl _) (by simp)).mono ?_
    simpa using he
  | @insert i S hi ih =>
    let h := fun a => f a + ∑ j ∈ S, 2*log (p (l j (a j)))
    apply Fund.announce i (l i) p hp ht (fun _ => h)
    · intro j
      apply ih
      · intro Y hY hh
        apply hf Y (fun a ha => (hY ha).1)
        intro a ha b hb u hu
        rcases mem_insert.mp hu with rfl|hu
        · exact (hY ha).2.trans (hY hb).2.symm
        exact hh a ha b hb u hu
      intro a _
      exact le_rfl
    intro a ha
    have he' := he a ha
    rw [sum_insert hi] at he'
    unfold h
    linarith

lemma Fund.uniform {J : Type} [Fintype J] [Nonempty J] (S : Finset ι) (l : ι → α → J)
    {c : ℝ} (hc : (Fintype.card J:ℝ) ≤ exp c)
    (hf : ∀ Y ⊆ X, (∀ a ∈ Y, ∀ b ∈ Y, ∀ i ∈ S, l i (a i) = l i (b i)) → Fund B Y f)
    (he : ∀ x ∈ X, g x ≤ f x - 2*c*S.card) :
    Fund B X g := by
  have hj : 0 < (Fintype.card J:ℝ) := by positivity
  refine Fund.reveal S l (fun _ => (Fintype.card J:ℝ)⁻¹) (fun _ => by positivity)
    (by simp) hf ?_
  intro a ha
  rw [sum_const,nsmul_eq_mul,log_inv]
  have h := (log_le_iff_le_exp hj).mpr hc
  linarith [he a ha,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) S.card)]

end LongTails.Proofs.PowerMarginOrbit
