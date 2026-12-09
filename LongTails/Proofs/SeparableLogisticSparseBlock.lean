import LongTails.Proofs.SeparableLogisticSeparatorDecrement

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticSeparatorDecrement
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSparseBlock

lemma slow_block {P : ℕ → ℝ} {δ m : ℝ} (hδ : 0 ≤ δ) (K : ℕ) (h₁ : m ≤ P 1)
    (hK : P (K+1) < (1+δ)^K*m) :
    ∃ j < K,P (j+2)-P (j+1) ≤ δ*P (j+1) := by
  by_contra! hh
  have hg (j : ℕ) (hj : j ≤ K) : (1+δ)^j*m ≤ P (j+1) := by
    induction j with
    | zero => simpa using h₁
    | succ j ih =>
      have hprior := ih (by omega)
      have hmult := mul_le_mul_of_nonneg_left hprior (by linarith : 0 ≤ 1+δ)
      rw [pow_succ]; nlinarith only [hmult,hh j (by omega)]
  exact (not_lt_of_ge (hg K le_rfl)) hK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def active (x : ι → E) (B θ : ℝ) (s v : ℕ) : Finset ι := by
  classical exact Finset.univ.filter fun i => ∃ k,s ≤ k ∧ k<v ∧ i ∈ touch x B θ k

omit [DecidableEq ι] in
lemma active_iff (x : ι → E) (B θ : ℝ) (s v : ℕ) (i : ι) :
    i ∈ active x B θ s v ↔ ∃ k,s ≤ k ∧ k<v ∧ i ∈ touch x B θ k := by classical simp [active]

lemma subblock (x : ι → E) (u : E) {B θ m C δ : ℝ} (A : Finset ι) (s t v T : ℕ)
    (hst : s ≤ t) (htv : t ≤ v) (hvT : v ≤ T) (hx : ∀ i,‖x i‖ ≤ 1)
    (hu : ‖u‖^2 ≤ C) (hC : 1 ≤ C) (hsep : ∀ i ∈ A,1 ≤ ⟪u,x i⟫)
    (hfeas : ∀ i,0 ≤ ⟪point x B s,x i⟫) (hθ : 0 < θ) (hB : 0 < B) (hm : 0 < m)
    (hδ : 0 ≤ δ) (hsmall : 64*C*δ ≤ 1)
    (hA : ∀ k,s ≤ k → k < v → touch x B θ k ⊆ A)
    (hpre : m ≤ total x B t-total x B s)
    (hstep : total x B v-total x B t ≤ δ*(total x B t-total x B s))
    (hτ : 1/(B*θ) ≤ δ*m) (hghost : (1+C)*((Fintype.card ι : ℝ)*T*θ) ≤ m/8) :
    ∃ u' : E,‖u'‖^2 ≤ ‖u‖^2-1/2 ∧ ∀ i ∈ active x B θ t v,1 ≤ ⟪u',x i⟫ := by
  let H := total x B t-total x B s
  let d := point x B t-point x B s
  let v₀ := H⁻¹ • d
  let c := fun i => coeff x B t i-coeff x B s i
  have hH : 0 < H := hm.trans_le hpre
  have hsum : ∑ i,c i=H := Finset.sum_sub_distrib _ _
  have hd : d=∑ i,c i • x i := by
    have hh := point_interval x B s t
    change point x B s+∑ i,c i • x i=point x B t at hh
    dsimp only [d]; rw [← hh]; abel
  have hc (i) : 0 ≤ c i := sub_nonneg.mpr (coeff_mono x B i hst)
  have hvnorm : ‖v₀‖ ≤ 1 := by
    rw [show ‖v₀‖=‖d‖/H by simp [v₀,norm_smul,Real.norm_eq_abs,abs_of_pos hH,div_eq_inv_mul]]
    rw [div_le_one hH]
    exact norm_diff_le x B hx hst
  have hp : 7/8 ≤ ⟪u,v₀⟫ := by
    have hh := weighted_separator x u A c hc hC hu hx hsep
    have hz := ghost_bound x A s t T hst (htv.trans hvT) hθ.le (fun k hs hk => hA k hs (hk.trans_le htv))
    change ∑ i ∈ Aᶜ,c i ≤ _ at hz
    rw [hsum,← hd] at hh
    dsimp only [v₀]; rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hH]
    change m ≤ H at hpre
    nlinarith only [hh,hpre,hghost,mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 1+C)]
  apply subtract_mean (active x B θ t v) hC hu hδ hsmall hvnorm hp
  · intro i hi
    obtain ⟨k,hk,hk',hhi⟩ := (active_iff x B θ t v i).mp hi
    exact hsep i (hA k (hst.trans hk) hk' hhi)
  · intro i hi
    obtain ⟨k,hk,hk',hhi⟩ := (active_iff x B θ t v i).mp hi
    have hscore := margin_touched x hB hθ k i (Finset.mem_filter.mp hhi).2
    have hmove := (abs_le.mp (margin_move x B hx hk i)).1
    have hb := total_mono x B hk'.le
    dsimp only [v₀,d]; rw [real_inner_smul_left,inner_sub_left,← div_eq_inv_mul,div_le_iff₀ hH]
    change total x B v-total x B t ≤ δ*H at hstep
    change m ≤ H at hpre
    linarith only [hscore,hmove,hb,hstep,hτ,hfeas i,mul_le_mul_of_nonneg_left hpre hδ]

end LongTails.Proofs.SeparableLogisticSparseBlock
