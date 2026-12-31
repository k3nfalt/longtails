import LongTails.Proofs.PowerMarginSpectral
import LongTails.Proofs.PowerMarginPayout

namespace LongTails.Proofs.PowerMarginRankTrace

open Real Finset PowerMarginSpectral
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A U : E →ₗ[ℝ] E}

lemma dim_modify (A U : E →ₗ[ℝ] E) (z : ℝ) :
    Module.finrank ℝ (LinearMap.range (modify A U z)) ≤
      Module.finrank ℝ (LinearMap.range A) + Module.finrank ℝ (LinearMap.range U) := by
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro y ⟨x,rfl⟩
  change A x + z • U x - (64:ℝ) • z • U (z • U x) ∈ _
  rw [add_sub_assoc]
  refine Submodule.mem_sup.mpr ⟨A x,⟨x,rfl⟩,_,?_,rfl⟩
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ ⟨x,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨_,rfl⟩)

lemma support (ha : A.IsSymmetric) :
    #{i | ha.eigenvalues rfl i ≠ 0} ≤ Module.finrank ℝ (LinearMap.range A) := by
  classical
  let S := univ.filter fun i => ha.eigenvalues rfl i ≠ 0
  let X := ha.eigenvectorBasis rfl
  have hm (i : S) : X i.val ∈ LinearMap.range A := by
    have hi : ha.eigenvalues rfl i.val ≠ 0 := (mem_filter.mp i.property).2
    refine ⟨(ha.eigenvalues rfl i.val)⁻¹ • X i.val,?_⟩
    rw [map_smul,show A (X i.val) = ha.eigenvalues rfl i.val • X i.val from
      ha.apply_eigenvectorBasis rfl i.val,inv_smul_smul₀ hi]
  let b : S → LinearMap.range A := fun i => ⟨X i.val,hm i⟩
  have hb : LinearIndependent ℝ b :=
    LinearIndependent.of_comp (LinearMap.range A).subtype
      (X.orthonormal.linearIndependent.comp (fun i : S => i.val) Subtype.val_injective)
  simpa only [Fintype.card_coe] using hb.fintype_card_le_finrank

noncomputable def excess (A : E →ₗ[ℝ] E) (ha : A.IsSymmetric) :=
  mass A ha - (Module.finrank ℝ E:ℝ)

lemma envelope (ha : A.IsSymmetric) {x : E} (hx : ‖x‖ = 1) :
    exp ⟪x,A x⟫ ≤ 1 + excess A ha + Module.finrank ℝ (LinearMap.range A) := by
  let X := ha.eigenvectorBasis rfl
  let a := ha.eigenvalues rfl
  let w := fun i => ⟪X i,x⟫^2
  have hw : ∑ i, w i = 1 := by simp only [w,X.sum_sq_inner_right,hx,one_pow]
  have hv : ∑ i, a i * w i = ⟪x,A x⟫ := by
    rw [← X.sum_inner_mul_inner]
    apply sum_congr rfl
    intro i _
    have hh : A (X i) = a i • X i := ha.apply_eigenvectorBasis rfl i
    rw [← ha (X i) x,hh,real_inner_smul_left,real_inner_comm (X i) x]
    unfold w
    ring
  let t := ⟪x,A x⟫
  have ht := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_right (tangent t (a i)) (show 0 ≤ w i by exact sq_nonneg _)
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hw,hv,mul_one] at ht
  have h₁ : exp t ≤ ∑ i, exp (a i)*w i := by unfold t at *; linarith only [ht]
  have h₂ (i) : exp (a i)*w i ≤ w i + (exp (a i) - 1) + (if a i ≠ 0 then (1:ℝ) else 0) := by
    have hi := (single_le_sum (f:=w) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq hw
    split
    · nlinarith only [hi,exp_pos (a i),show 0 ≤ w i from sq_nonneg _]
    next h =>
      rw [not_ne_iff.mp h,exp_zero]
      linarith
  have hh := h₁.trans (sum_le_sum fun i _ => h₂ i)
  rw [sum_add_distrib,sum_add_distrib,hw,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (Nat.cast_le.mpr (support ha)))

lemma excess_zero (h : (0 : E →ₗ[ℝ] E).IsSymmetric) : excess 0 h = 0 := by
  have h₁ (i) : h.eigenvalues rfl i = 0 := by
    have hh := congrArg norm (h.apply_eigenvectorBasis rfl i)
    rw [LinearMap.zero_apply,norm_zero,norm_smul,(h.eigenvectorBasis rfl).orthonormal.1 i,
      mul_one] at hh
    exact norm_eq_zero.mp hh.symm
  simp only [excess,mass,h₁,exp_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sub_self]

open PowerMarginPayout DuelingBinaryTesting

variable {S : Type}

lemma propagate (step : S → Bool → S) (p b : S → ℝ) (hp : ∀ s, p s ∈ Set.Icc (1/4:ℝ) (3/4))
    (D L : S → E →ₗ[ℝ] E) (hd : ∀ s, (D s).IsSymmetric) (hl : ∀ s, (L s).IsSymmetric)
    (hc : ∀ s, ∃ r : ℝ, 0 ≤ r ∧ ∀ x, D s (D s (D s x)) = r^2 • D s x)
    (hr : ∀ s, Module.finrank ℝ (LinearMap.range (D s)) ≤ 2)
    (he : ∀ s z, L (step s z) = modify (L s) (D s) (((if z then 1 else 0)-p s)*b s))
    (g : S → ℝ)
    (hg : ∀ s, g s ≤ 1 + excess (L s) (hl s) + Module.finrank ℝ (LinearMap.range (L s)))
    (n : ℕ) (s : S) :
    payoff step p g n s ≤ 1 + excess (L s) (hl s) + Module.finrank ℝ (LinearMap.range (L s)) + 2*n := by
  induction n generalizing s with
  | zero => simpa only [payoff,Nat.cast_zero,mul_zero,add_zero] using hg s
  | succ n ih =>
    obtain ⟨r,hr₀,hr'⟩ := hc s
    have hh := binary (hl s) (hd s) hr₀ hr' (hp s) (b s)
    dsimp only at hh
    have htrue := he s true
    have hfalse := he s false
    simp only [ite_true,ite_false,Bool.false_eq_true,zero_sub] at htrue hfalse
    have hmass : p s * mass (L (step s true)) (hl _) + (1-p s) * mass (L (step s false)) (hl _)
        ≤ mass (L s) (hl s) := by
      simp only [htrue,hfalse]
      exact hh
    have hdim (z) : (Module.finrank ℝ (LinearMap.range (L (step s z))):ℝ) ≤
        Module.finrank ℝ (LinearMap.range (L s)) + (2:ℝ) := by
      rw [he]
      exact_mod_cast (dim_modify _ _ _).trans (Nat.add_le_add_left (hr s) _)
    have ht (z) : payoff step p g n (step s z) ≤ 1 + excess (L (step s z)) (hl _) +
        (Module.finrank ℝ (LinearMap.range (L s)) + (2:ℝ)) + 2*n :=
      (ih _).trans (add_le_add (add_le_add le_rfl (hdim z)) le_rfl)
    rw [payoff,mix,Nat.cast_succ]
    unfold excess at ht ⊢
    linarith only [hmass, mul_le_mul_of_nonneg_left (ht true) (by linarith [(hp s).1] : 0 ≤ p s),
      mul_le_mul_of_nonneg_left (ht false) (by linarith [(hp s).2] : 0 ≤ 1-p s)]

end LongTails.Proofs.PowerMarginRankTrace
