import LongTails.Proofs.SeparableLogisticRingWitness
import LongTails.Proofs.SeparableLogisticCopiedModerate

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingHelper
open LongTails.Proofs.SeparableLogisticRingFrame
open LongTails.Proofs.SeparableLogisticHelper (make)
open LongTails.Proofs.SeparableLogisticCopiedData
open LongTails.Proofs.SeparableLogisticCopiedModerate (pair)
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRingModerate

set_option maxHeartbeats 1600000 in
lemma symmetric {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN : r ≤ N)
    {G : Fin r → Fin r → ℝ} {f σ s g θ B : ℝ} (hC : Coupled G f σ) (hg : 0 < g) (hs : 0 < s) (he : s=1-σ)
    (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+s/(N : ℝ))^2/(s-(r : ℝ)*g^2) ≤ 1)
    (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ s) (hθN : θ ≤ (N : ℝ)*g^2)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) :
    ∃ (I : Instance p) (x k : ℕ → ℝ) (c₁ c₂ : ℝ), x 0 = θ ∧ (N : ℝ)*g^2/2 ≤ k 0 ∧
      0 ≤ c₁ ∧ c₁ ≤ s ∧ c₁*(s-2*θ) ≤ s*c₂ ∧
      (∀ t, x (t+1) = x t+s*Real.sigmoid (-(B*x t))-(s-2*θ)*Real.sigmoid (-(B*k t))) ∧
      (∀ t, k (t+1) = k t-c₁*Real.sigmoid (-(B*x t))+c₂*Real.sigmoid (-(B*k t))) ∧
      ∀ t, Real.sigmoid (-(B*x t))/(p.n : ℝ) ≤
        loss I.val ((step I.val (B*(p.n : ℝ)/p.R^2))^[t+1] 0) := by
  classical
  let index : (Fin r ⊕ Fin N) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let emb : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let last : Fin p.n := ⟨r,by omega⟩
  have hf (j : Fin r) : emb j ≠ last := by
    intro h
    have hh := congrArg Fin.val h
    change (j : ℕ)=r at hh
    omega
  obtain ⟨u,v,hu,ho,hv⟩ := frame emb last hf hC (by linarith : (r : ℝ)*g^2 ≤ 1-σ)
  have hrpos : 0 < Fintype.card (Fin r) := by simp; omega
  have hr1 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hNr : (r : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  let τ := s-2*θ
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  let ρ := s-(r : ℝ)*g^2
  let q := (g^2+τ/(N : ℝ))/ρ
  let t : Fin r → ℝ := fun _ => q
  have ht (i : Fin r) : t i = q := rfl
  let h := make u v t g
  let y := fun i : Fin r => g • u+v i
  have hqρ : q*ρ = g^2+τ/(N : ℝ) := div_mul_cancel₀ _ hρ.ne'
  have hτN : 0 ≤ τ/(N : ℝ) := div_nonneg hτ hNp.le
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hρ.le
  have hor (k : Fin r) : ⟪v k,u⟫ = 0 := (real_inner_comm _ _).trans (ho k)
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hG (j i : Fin r) : ⟪y j,y i⟫=G j i := by
    simp only [y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, hor, hv, huu]
    ring
  have hhu : ⟪h,u⟫ = g := by
    simp only [h, make, inner_sub_left, sum_inner, real_inner_smul_left, hor, huu]
    simp
  have hhv (i : Fin r) : ⟪h,v i⟫ = -(τ/(N : ℝ))-g^2 := by
    simp only [h, make, inner_sub_left, sum_inner, real_inner_smul_left, ho, hv, t]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, row_sum hC i, ← he]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : q*(s-(r : ℝ)*g^2) = g^2+τ/(N : ℝ) := hqρ
    linarith
  have hcross (i : Fin r) : ⟪h,y i⟫ = -(τ/(N : ℝ)) := by
    change ⟪h,g • u+v i⟫ = _
    rw [inner_add_right, real_inner_smul_right, hhu, hhv]
    ring
  have hsq' : ‖h‖^2 = g^2+(r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ := by
    have h1 : ‖h‖^2 = g*⟪h,u⟫-∑ i, t i*⟪h,v i⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have e : h = g • u-∑ i, t i • v i := rfl
      calc
        ⟪h,h⟫ = ⟪h,g • u-∑ i, t i • v i⟫ := congrArg (fun w => ⟪h,w⟫) e
        _ = _ := by
          rw [inner_sub_right, real_inner_smul_right, inner_sum]
          simp_rw [real_inner_smul_right]
    rw [h1, hhu]
    simp only [hhv, t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : (g^2+τ/(N : ℝ))^2/ρ = q*(g^2+τ/(N : ℝ)) := by
      rw [← hqρ]; field_simp
    rw [mul_div_assoc, e2]
    ring
  have hτs : τ/(N : ℝ) ≤ s/(N : ℝ) := div_le_div_of_nonneg_right (by dsimp [τ]; linarith) hNp.le
  have hnorm : ‖h‖ ≤ 1 := by
    have hle : ‖h‖^2 ≤ 1 := by
      rw [hsq']
      apply le_trans _ hfit
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ g^2+τ/(N : ℝ))
        (by linarith : g^2+τ/(N : ℝ) ≤ g^2+s/(N : ℝ)) 2
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (by positivity : (0:ℝ) ≤ r)) hρ.le
      linarith
    nlinarith [norm_nonneg h]
  have hy (i : Fin r) : ‖y i‖=1 := by
    have hh := hG i i
    rw [real_inner_self_eq_norm_sq, hC.diag] at hh
    nlinarith [norm_nonneg (y i)]
  have hrows (i : Fin r) : ⟪∑ j,y j,y i⟫ = s := by
    rw [sum_inner]
    simp_rw [hG]
    rw [row_sum hC i, he]
  let I : Data p := data index y h p.R
  have hκ : 0 < Fintype.card (Fin N) := by simp; omega
  have hI : margin I = p.γ ∧ radius I = p.R :=
    ⟨(exact_margin index u v t p.R g hR.le hg.le hu ho (fun _ => hq0) hκ).trans hγ,
      exact_radius index y h p.R hR.le hnorm hy ⟨0,by omega⟩⟩
  let c₁ := (r : ℝ)*(τ/(N : ℝ))
  let c₂ := (N : ℝ)*‖h‖^2
  let x₀ := θ
  let k₀ := ⟪path y h (N : ℝ) B 0,h⟫
  let S := pair B s τ c₁ c₂ x₀ k₀
  have hpath (m : ℕ) : (∀ i, ⟪path y h (N : ℝ) B m,y i⟫ = (S m).1) ∧
      ⟪path y h (N : ℝ) B m,h⟫ = (S m).2 := by
    induction m with
    | zero =>
      refine ⟨fun i => ?_,rfl⟩
      change ⟪(1/2:ℝ) • ((∑ j,y j)+(N : ℝ) • h),y i⟫ = θ
      rw [real_inner_smul_left,inner_add_left,hrows,real_inner_smul_left,hcross]
      dsimp only [τ]; field_simp; ring
    | succ m ih =>
      obtain ⟨hyi,hhi⟩ := ih
      have hhy (j : Fin r) : ⟪y j,h⟫ = -(τ/(N : ℝ)) := (real_inner_comm _ _).trans (hcross j)
      constructor
      · intro i
        change ⟪path y h (N : ℝ) B m+(∑ j, Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,y j⟫)) • y j)+
          ((N : ℝ)*Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,h⟫))) • h,y i⟫ = _
        simp only [inner_add_left,real_inner_smul_left,hyi,hhi,hcross]
        rw [← Finset.smul_sum,real_inner_smul_left,hrows]
        change _ = (S m).1+s*Real.sigmoid (-(B*(S m).1))-τ*Real.sigmoid (-(B*(S m).2))
        field_simp; ring
      · change ⟪path y h (N : ℝ) B m+(∑ j, Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,y j⟫)) • y j)+
          ((N : ℝ)*Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,h⟫))) • h,h⟫ = _
        simp only [inner_add_left,real_inner_smul_left,hyi,hhi,sum_inner,hhy,
          real_inner_self_eq_norm_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul]
        change _ = (S m).2-c₁*Real.sigmoid (-(B*(S m).1))+c₂*Real.sigmoid (-(B*(S m).2))
        dsimp only [c₁,c₂]; ring
  have hk0 : (N : ℝ)*g^2/2 ≤ k₀ := by
    change (N : ℝ)*g^2/2 ≤ ⟪(1/2:ℝ) • ((∑ j,y j)+(N : ℝ) • h),h⟫
    rw [real_inner_smul_left,inner_add_left,sum_inner,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hhy (j : Fin r) : ⟪y j,h⟫ = -(τ/(N : ℝ)) := (real_inner_comm _ _).trans (hcross j)
    simp only [hhy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hkey : (r : ℝ)*(τ/(N : ℝ)) ≤ (N : ℝ)*((r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ) := by
      have hNτ : (N : ℝ)*(τ/(N : ℝ)) = τ := by field_simp
      have h2 : (τ/(N : ℝ))*ρ ≤ (N : ℝ)*(g^2+τ/(N : ℝ))^2 := by
        have hρle : ρ ≤ (N : ℝ)*(τ/(N : ℝ))+2*(N : ℝ)*g^2 := by
          rw [hNτ]; dsimp only [ρ,τ]
          nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ r) (sq_nonneg g),hθN]
        nlinarith [mul_le_mul_of_nonneg_left hρle hτN,mul_nonneg hNp.le (sq_nonneg (g^2))]
      have h3 : τ/(N : ℝ) ≤ (N : ℝ)*((g^2+τ/(N : ℝ))^2/ρ) := by
        rw [← mul_div_assoc,le_div_iff₀ hρ]; exact h2
      calc
        _ ≤ (r : ℝ)*((N : ℝ)*((g^2+τ/(N : ℝ))^2/ρ)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ r)
        _ = _ := by ring
    rw [hsq']
    have hexp : (N : ℝ)*(g^2+(r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ) =
        (N : ℝ)*g^2+(N : ℝ)*((r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ) := by ring
    rw [hexp]
    linarith only [hkey]
  have hc1 : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc1s : c₁ ≤ s := by
    dsimp only [c₁]
    rw [← mul_div_assoc,div_le_iff₀ hNp]
    nlinarith [mul_le_mul_of_nonneg_left hNr hs.le,
      mul_nonneg (by linarith : (0:ℝ) ≤ r) (show 0 ≤ s-τ by dsimp [τ]; linarith)]
  have hC : c₁*τ ≤ s*c₂ := by
    have hρs : ρ ≤ s := by dsimp [ρ]; nlinarith [sq_nonneg g]
    have hlow : (r : ℝ)*(τ/(N : ℝ))^2/s ≤ ‖h‖^2 := by
      rw [hsq']
      have h1 : (r : ℝ)*(τ/(N : ℝ))^2/s ≤ (r : ℝ)*(τ/(N : ℝ))^2/ρ :=
        div_le_div_of_nonneg_left (by positivity) hρ hρs
      have h2 : (r : ℝ)*(τ/(N : ℝ))^2/ρ ≤ (r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ := by
        apply div_le_div_of_nonneg_right _ hρ.le
        apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ r)
        exact pow_le_pow_left₀ hτN (by nlinarith [sq_nonneg g]) 2
      nlinarith [sq_nonneg g]
    rw [div_le_iff₀ hs] at hlow
    dsimp only [c₁,c₂]
    have hNτ : (N : ℝ)*(τ/(N : ℝ)) = τ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlow hNp.le]
  refine ⟨⟨I,hI⟩,fun m => (S m).1,fun m => (S m).2,c₁,c₂,rfl,hk0,hc1,hc1s,hC,
    fun m => rfl,fun m => rfl,fun m => ?_⟩
  have hval := row_loss I ((B/p.R) • path y h (N : ℝ) B m) (index (.inl ⟨0,by omega⟩))
  have hscore := score_scaled I (normalized index y h) hR.ne' (signed_row index y h p.R) B
    (path y h (N : ℝ) B m) (index (.inl ⟨0,by omega⟩))
  rw [hscore] at hval
  simp only [normalized,Equiv.symm_apply_apply,Sum.elim_inl] at hval
  rw [(hpath m).1] at hval
  change _ ≤ loss I ((step I _)^[m+1] 0)
  rw [path_scaled I _ hR.ne' (signed_row index y h p.R),normalized_path]
  simpa using hval

end LongTails.Proofs.SeparableLogisticRingModerate
