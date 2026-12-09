import LongTails.Proofs.SeparableLogisticReplication
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace LongTails.Proofs.SeparableLogisticRowSpan

open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

lemma compress (p : Params) (x : ι → E) (u : E) (hu : ‖u‖=1) (huS : u ∈ Submodule.span ℝ (Set.range x))
    (c : ι → ℕ) (hc : ∀ i,0 < c i) (hn : ∑ i,c i=(p.n:ℕ)) :
    ∃ I : E →ₗ[ℝ] Point p, ‖I u‖=1 ∧ (∀ i,‖I (x i)‖=‖x i‖) ∧
      ∀ v i,⟪I v,I (x i)⟫=⟪v,x i⟫ := by
  classical
  let S := Submodule.span ℝ (Set.range x)
  have hmem (i : ι) : x i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hd₀ : Module.finrank ℝ S ≤ Fintype.card ι := by
    apply (finrank_span_le_card (Set.range x)).trans
    rw [Set.toFinset_card]; exact Fintype.card_range_le x
  have hd : Fintype.card ι ≤ (p.n:ℕ) := by
    rw [← hn]; simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => show 1 ≤ c i from hc i)
  have hne : (⟨u,huS⟩ : S) ≠ 0 := by
    intro h
    have he : u=0 := congrArg Subtype.val h
    simp [he] at hu
  let : Nontrivial S := ⟨⟨_,_,hne⟩⟩
  let d : ℕ+ := ⟨Module.finrank ℝ S,Module.finrank_pos⟩
  let p' : Params := ⟨d,p.ε,p.γ,p.R⟩
  have hdn : (p'.n:ℕ) ≤ p.n := hd₀.trans hd
  let J := (SeparableLogisticReplication.embed (p := p') (p' := p) (Fin.castLEEmb hdn)).comp
    (stdOrthonormalBasis ℝ S).repr.toLinearIsometry
  let I := J.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap
  have keep (z : E) (hz : z ∈ S) : ‖I z‖=‖z‖ := by
    change ‖J (S.orthogonalProjectionOnto z)‖=_
    rw [J.norm_map,S.norm_orthogonalProjectionOnto_apply hz]
  refine ⟨I,(keep u huS).trans hu,fun i => keep (x i) (hmem i),?_⟩
  intro w i
  let y : S := ⟨x i,hmem i⟩
  change ⟪J (S.orthogonalProjectionOnto w),J (S.orthogonalProjectionOnto (y:E))⟫=_
  rw [J.inner_map_map,S.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_right y w

end LongTails.Proofs.SeparableLogisticRowSpan
