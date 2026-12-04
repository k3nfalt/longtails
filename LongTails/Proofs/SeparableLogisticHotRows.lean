import LongTails.Proofs.SeparableLogisticHotPrefix

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticRepeatedData
open LongTails.Proofs.SeparableLogisticHotPrefix
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHotRows

variable {p : Params} {r k : ℕ}

noncomputable def helpers (index : (Fin r ⊕ Fin k) ≃ Fin p.n) : Finset (Fin p.n) :=
  Finset.univ.image (fun j : Fin k => index (.inr j))

lemma helper_mem (index : (Fin r ⊕ Fin k) ≃ Fin p.n) (i : Fin p.n) :
    i∈helpers index ↔ ∃ j : Fin k,index (.inr j)=i := by simp [helpers]

lemma reading (index : (Fin r ⊕ Fin k) ≃ Fin p.n) (y : Fin r → Point p) (h z : Point p) (t : ℕ) (B : ℝ) :
    let x := normalized index y h
    2*⟪nominal x B (helpers index) t,z⟫=(∑ i,⟪y i,z⟫)+(2*(t:ℝ)+1)*k*⟪h,z⟫ := by
  let x := normalized index y h
  have hhot : ∑ i∈helpers index,x i=(k:ℝ) • h := by
    rw [helpers,Finset.sum_image (by intro i _ j _ hij; exact Sum.inr.inj (index.injective hij))]
    simp [x,normalized,Nat.cast_smul_eq_nsmul]
  have hsum : ∑ i,⟪x i,z⟫=(∑ i,⟪y i,z⟫)+k • ⟪h,z⟫ := sum_rows index y h (fun v => ⟪v,z⟫)
  change 2*⟪point x B 1+(t:ℝ) • ∑ i∈helpers index,x i,z⟫=_
  rw [hhot,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  simp only [point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,sum_inner,real_inner_smul_left,
    ← Finset.mul_sum,hsum,nsmul_eq_mul]
  ring

lemma prepare (index : (Fin r ⊕ Fin k) ≃ Fin p.n) (y : Fin r → Point p) (h : Point p)
    (w : Fin r → ℝ) (J : ℕ) {s u D Z V B : ℝ} (hu : u=2*(J:ℝ)+1)
    (hk : 0<(k:ℝ)) (hV : 0<V) (hB : 0<B)
    (hx : ∀ i,‖normalized index y h i‖≤1)
    (hsum : ∀ i,∑ j,⟪y j,y i⟫=s)
    (hcross : ∀ i,⟪h,y i⟫=(2*w i-s)/(u*k)) (hZ : ‖h‖^2≤Z)
    (hw : ∀ i,0≤w i ∧ w i≤D) (hD : 0<J → 4*D≤s)
    (hactive : 0<J → 4*V*u≤s)
    (hpass : 0<J → 2*r*D/(u*k)+4*V≤r*s/(u*k)-k*(u-2)*Z)
    (hroom : (p.n:ℝ)*J*Real.exp (-(B*V))≤V) :
    let x := normalized index y h
    let A := helpers index
    (∀ t≤J,‖point x B (t+1)-nominal x B A t‖≤(p.n:ℝ)*t*Real.exp (-(B*V))) ∧
    (∀ i,⟪nominal x B A J,y i⟫=w i) ∧
    (∀ t<J,⟪point x B (t+1),h⟫≤-V) := by
  let x := normalized index y h
  let A := helpers index
  let W := fun t => nominal x B A t
  have hu' : 0<u := by rw [hu]; positivity
  have hub : 0<u*k := mul_pos hu' hk
  have Ha (t i) : 2*⟪W t,y i⟫ = s+(2*(t:ℝ)+1)*(2*w i-s)/u := by
    have hh := reading index y h (y i) t B
    change 2*⟪W t,y i⟫=_ at hh
    rw [hh,hsum i,hcross i]
    field_simp
  have warm (i) : ⟪W J,y i⟫=w i := by
    have hh := Ha J i
    rw [← hu,mul_div_cancel_left₀ _ hu'.ne'] at hh
    linarith
  have H₁ (t) (ht : t<J) (i) : 2*V≤⟪W t,y i⟫ := by
    have htt : (t:ℝ)+1≤J := by exact_mod_cast ht
    have hz := (eq_div_iff hu'.ne').mpr (show ((2*⟪W t,y i⟫-s)*u)=(2*(t:ℝ)+1)*(2*w i-s) by
      have h := Ha t i
      field_simp at h
      linarith only [h])
    have hstep : 2*(t:ℝ)+1≤u-2 := by linarith only [hu,htt]
    specialize hD (by omega)
    specialize hactive (by omega)
    have hwt := hw i
    apply (mul_le_mul_iff_right₀ hu').mp
    have hh := (eq_div_iff hu'.ne').mp hz
    nlinarith only [hh,mul_le_mul_of_nonneg_right hstep (show 0≤s-2*w i by linarith),
      mul_nonneg hu'.le hwt.1,hwt.2,hD,hactive]
  have H₂ (t) (ht : t<J) : ⟪W t,h⟫≤-(2*V) := by
    have htt : (t:ℝ)+1≤J := by exact_mod_cast ht
    specialize hpass (by omega)
    have hh := reading index y h h t B
    change 2*⟪W t,h⟫=_ at hh
    simp_rw [show ∀ j, ⟪y j,h⟫=(2*w j-s)/(u*k) from fun j => (real_inner_comm _ _).trans (hcross j)] at hh
    rw [real_inner_self_eq_norm_sq] at hh
    have hsum' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      div_le_div_of_nonneg_right (show 2*w i-s≤2*D-s by linarith only [(hw i).2]) hub.le)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum'
    have hrel : 2*(t:ℝ)+1≤u-2 := by linarith only [hu,htt]
    have hu₂ : 0≤u-2 := le_trans (by positivity : 0≤2*(t:ℝ)+1) hrel
    have hnorm := mul_le_mul (mul_le_mul_of_nonneg_right hrel hk.le) hZ (sq_nonneg _) (mul_nonneg hu₂ hk.le)
    rw [show (r:ℝ)*((2*D-s)/(u*k))=2*r*D/(u*k)-r*s/(u*k) by ring] at hsum'
    nlinarith only [hh,hsum',hnorm,hpass]
  have hbound (t : ℕ) (ht : t≤J) := actual x A hB.le hV.le hx J (fun l hl j hj => by
    obtain ⟨i,rfl⟩ := (helper_mem index j).mp hj
    simpa only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inr] using H₂ l hl) (fun l hl j hj => by
    obtain ⟨a,rfl⟩ := index.surjective j
    cases a with
    | inl i => simpa only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inl] using H₁ l hl i
    | inr i => exact (hj ((helper_mem index _).mpr ⟨i,rfl⟩)).elim) (by simpa using hroom) t ht
  refine ⟨fun t ht => by simpa using hbound t ht,warm,?_⟩
  intro t ht
  have hk₀ : 0<k := by exact_mod_cast hk
  let j : Fin k := ⟨0,hk₀⟩
  have hn : ‖h‖≤1 := by simpa [normalized] using hx (index (.inr j))
  have hd : ‖point x B (t+1)-W t‖≤V := by
    apply (hbound t ht.le).trans
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) (by positivity))
      (Real.exp_pos _).le).trans hroom
  have hdot := (real_inner_le_norm (point x B (t+1)-W t) h).trans (mul_le_mul hd hn (norm_nonneg _) hV.le)
  rw [inner_sub_left,mul_one] at hdot
  linarith only [H₂ t ht,hdot]

end LongTails.Proofs.SeparableLogisticHotRows
