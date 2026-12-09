import LongTails.Proofs.SeparableLogisticReplication
import Mathlib.Analysis.InnerProductSpace.Adjoint

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LogisticTargetSpan

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : Params}

noncomputable def score (x : Fin p.n → E) (u : E) : ℝ := ⨅ i, ⟪u,x i⟫

noncomputable def unitMargin (x : Fin p.n → E) := ⨆ u : {u : E // ‖u‖ = 1}, score x u.val

noncomputable def ballMargin (x : Fin p.n → E) := ⨆ u : {u : E // ‖u‖ ≤ 1}, score x u.val

private lemma bounded (x : Fin p.n → E) (P : E → Prop) (h : ∀ u, P u → ‖u‖ ≤ 1) :
    BddAbove (Set.range (fun u : {u // P u} => score x u.val)) := by
  refine ⟨‖x 0‖, ?_⟩
  rintro _ ⟨u,rfl⟩
  exact (ciInf_le (Finite.bddBelow_range _) (0 : Fin p.n)).trans ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h u u.property)))

private lemma sphere_nonempty [Nontrivial E] : Nonempty {u : E // ‖u‖ = 1} := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  exact ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩⟩

lemma ball_unit [Nontrivial E] (x : Fin p.n → E) :
    ballMargin x = max 0 (unitMargin x) := by
  have := sphere_nonempty (E:=E)
  let : Nonempty {u : E // ‖u‖ ≤ 1} := ⟨⟨0,by simp⟩⟩
  have bu := bounded x (fun u => ‖u‖=1) (fun _ h => h.le)
  have bb := bounded x (fun u => ‖u‖≤1) (fun _ h => h)
  apply le_antisymm
  · apply ciSup_le
    intro v
    by_cases pos : 0 < score x v.val
    · have nz : v.val ≠ 0 := by intro he; simp [he,score] at pos
      have vp := norm_pos_iff.mpr nz
      let w : {u : E // ‖u‖=1} := ⟨‖v.val‖⁻¹ • v.val,by simp [norm_smul,nz]⟩
      apply le_trans _ ((le_ciSup bu w).trans (le_max_right ..))
      apply le_ciInf
      intro i
      have low := ciInf_le (Finite.bddBelow_range (fun j => ⟪v.val,x j⟫)) i
      change score x v.val ≤ ⟪v.val,x i⟫ at low
      change score x v.val ≤ ⟪‖v.val‖⁻¹ • v.val,x i⟫
      rw [real_inner_smul_left,←div_eq_inv_mul, le_div_iff₀ vp]
      exact (mul_le_of_le_one_right pos.le v.property).trans low
    · exact (le_of_not_gt pos).trans (le_max_left ..)
  · apply max_le
    · simpa [score,ballMargin] using le_ciSup bb (⟨0,by simp⟩ : {u : E // ‖u‖≤1})
    · exact ciSup_le fun u => le_ciSup bb ⟨u.val,u.property.le⟩

lemma ball_image [CompleteSpace E] [CompleteSpace F] (J : E →ₗᵢ[ℝ] F) (x : Fin p.n → E) :
    ballMargin (J ∘ x) = ballMargin x := by
  let : Nonempty {u : E // ‖u‖≤1} := ⟨⟨0,by simp⟩⟩
  let : Nonempty {u : F // ‖u‖≤1} := ⟨⟨0,by simp⟩⟩
  apply le_antisymm <;> apply ciSup_le <;> intro u
  · let A := J.toContinuousLinearMap
    let v := (ContinuousLinearMap.adjoint A) u.val
    have h : ‖v‖ ≤ 1 := by
      apply ((ContinuousLinearMap.adjoint A).le_opNorm _).trans
      apply (mul_le_of_le_one_left (norm_nonneg _) _).trans u.property
      simpa only [LinearIsometryEquiv.norm_map] using J.norm_toContinuousLinearMap_le
    apply le_trans _ (le_ciSup (bounded x _ (fun _ h => h)) ⟨v,h⟩)
    apply le_of_eq
    unfold score
    congr 1
    funext i
    exact (A.adjoint_inner_left (x i) u.val).symm
  · have h : ‖J u.val‖ ≤ 1 := (J.norm_map _).le.trans u.property
    apply le_trans _ (le_ciSup (bounded (J ∘ x) _ (fun _ h => h)) ⟨J u.val,h⟩)
    simp only [score,Function.comp_apply,J.inner_map_map, le_refl]

noncomputable def update (x : Fin p.n → E) (η : ℝ) (w : E) : E :=
  w - η • (-((p.n:ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w,x i⟫) • x i))

noncomputable def risk (x : Fin p.n → E) (w : E) : ℝ :=
  (∑ i, Real.log (1+Real.exp (-⟪w,x i⟫)))/(p.n:ℝ)

private lemma path (J : E →ₗᵢ[ℝ] F) (x : Fin p.n → E) (η : ℝ) (t : ℕ) :
    (update (J ∘ x) η)^[t] 0 = J ((update x η)^[t] 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih,update,Function.comp_apply,J.inner_map_map]
    simp

lemma represent [CompleteSpace E] [Nontrivial E] (x : Fin p.n → E)
    (hm : unitMargin x = p.γ) (hr : (⨆ i, ‖x i‖) = p.R) (gp : 0 < p.γ) (rp : 0 < p.R) :
    ∃ I : Instance p, ∀ η : ℝ, ∀ t : ℕ,
      loss I.val ((step I.val η)^[t] 0) = risk x ((update x η)^[t] 0) := by
  classical
  let S := Submodule.span ℝ (Set.range x)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let y (i : Fin p.n) : S := ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩
  have pos : 0 < ⨆ i, ‖x i‖ := hr ▸ rp
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup pos
  have yn : y i ≠ 0 := by
    intro z
    have hx : x i = 0 := congrArg Subtype.val z
    simp [hx] at hi
  let : Nontrivial S := ⟨⟨_,_,yn⟩⟩
  let d : ℕ+ := ⟨Module.finrank ℝ S,Module.finrank_pos⟩
  let q : Params := {p with n := d}
  have hd : (q.n:ℕ) ≤ p.n := by
    change (Set.range x).finrank ℝ ≤ (p.n:ℕ)
    simpa only [Fintype.card_fin] using finrank_range_le_card (R:=ℝ) x
  let J := (SeparableLogisticReplication.embed (p:=q) (p':=p) (Fin.castLEEmb hd)).comp
    (stdOrthonormalBasis ℝ S).repr.toLinearIsometry
  let D : Data p := ⟨J ∘ y, fun _ => true⟩
  have hx : S.subtypeₗᵢ ∘ y = x := rfl
  have he : ballMargin (J ∘ y) = ballMargin x :=
    (ball_image J y).trans ((ball_image S.subtypeₗᵢ y).symm.trans (congrArg ballMargin hx))
  rw [ball_unit,ball_unit,hm,max_eq_right gp.le] at he
  have keep : unitMargin (J ∘ y) = p.γ := by
    rcases le_total 0 (unitMargin (J ∘ y)) with h|h
    · rwa [max_eq_right h] at he
    · rw [max_eq_left h] at he; linarith
  have signed_eq : signed D = J ∘ y := by funext i; simp [signed,D]
  refine ⟨⟨D, ?_, ?_⟩, ?_⟩
  · change unitMargin (signed D) = p.γ
    rwa [signed_eq]
  · simpa [radius,D,Function.comp_def,J.norm_map,y] using hr
  · intro η t
    change risk (signed D) ((update (signed D) η)^[t] 0) = _
    rw [signed_eq,path,←hx,path]
    simp only [risk,Function.comp_apply,LinearIsometry.inner_map_map]

end LongTails.Proofs.LogisticTargetSpan
