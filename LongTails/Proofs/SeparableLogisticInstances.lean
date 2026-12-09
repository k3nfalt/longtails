import LongTails.Proofs.SeparableLogisticComparator

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticComparator
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticInstances

lemma radius_of_witness {p : Params} (D : Data p) {R : ℝ} (h : ∀ i, ‖D.x i‖ ≤ R)
    (i : Fin p.n) (hi : R ≤ ‖D.x i‖) : radius D = R := by
  apply le_antisymm (ciSup_le h)
  exact hi.trans (le_ciSup (Finite.bddAbove_range (fun j => ‖D.x j‖)) i)

lemma margin_of_barycenter {p : Params} (D : Data p) (u : Point p) {ι : Type*} [Fintype ι]
    (ind : ι → Fin p.n) (q : ι → ℝ)
    {g : ℝ} (hg : 0 ≤ g) (hu : ‖u‖ = 1) (hsep : ∀ i, g ≤ ⟪u, signed D i⟫)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (hbary : ∑ i, q i • signed D (ind i) = g • u) : margin D = g := by
  let low := fun w : {w : Point p // ‖w‖ = 1} => ⨅ i, ⟪w.val, signed D i⟫
  have bound (w : {w : Point p // ‖w‖ = 1}) : low w ≤ g := by
    have hs (i : Fin p.n) : low w ≤ ⟪w.val, signed D i⟫ :=
      ciInf_le (Finite.bddBelow_range (fun j => ⟪w.val, signed D j⟫)) i
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hs (ind i)) (hq i)
    rw [← Finset.sum_mul, hsum, one_mul] at hh
    have he : (∑ i, q i * ⟪w.val, signed D (ind i)⟫) = g * ⟪w.val, u⟫ := by
      have h := congrArg (fun v => ⟪w.val, v⟫) hbary
      simpa only [inner_sum, real_inner_smul_right] using h
    rw [he] at hh
    have hle := real_inner_le_norm w.val u
    rw [w.property, hu, one_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_left hle hg]
  have hbd : BddAbove (Set.range low) := ⟨g, by rintro _ ⟨w, rfl⟩; exact bound w⟩
  have : Nonempty {w : Point p // ‖w‖ = 1} := ⟨⟨u,hu⟩⟩
  exact le_antisymm (ciSup_le bound) ((le_ciInf hsep).trans (le_ciSup hbd ⟨u, hu⟩))

end LongTails.Proofs.SeparableLogisticInstances
