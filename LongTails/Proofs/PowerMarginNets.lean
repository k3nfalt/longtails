import LongTails.Proofs.PowerMarginMatrix

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginNets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma dyadic (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (l : ℕ) : ∃ S : Finset E, S.card ≤ 5^(Module.finrank ℝ E*l) ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ u ∈ S, ‖x-u‖ ≤ (1/2:ℝ)^l := by
  classical
  induction l with
  | zero =>
    exact ⟨{0},by simp,fun x h => ⟨0,by simp,by simpa using h⟩⟩
  | succ l ih =>
    obtain ⟨S,hS,h₁⟩ := ih
    obtain ⟨T,hT,_,h₂⟩ := PowerMarginMatrix.packing E
    let r := (1/2:ℝ)^(l+1)
    have hr : 0 < r := by unfold r; positivity
    refine ⟨(S ×ˢ T).image fun u => u.1 + r • u.2, ?_,?_⟩
    · rw [Nat.mul_succ,pow_add]
      exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hS hT)
    intro x hx
    obtain ⟨u,hu,hx'⟩ := h₁ x hx
    have hb : ‖r⁻¹ • (x-u)‖ ≤ 2 := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr]
      unfold r
      rw [pow_succ]
      linarith
    obtain ⟨v,hv,he⟩ := h₂ _ hb
    refine ⟨u+r • v,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
    have ht := mul_le_mul_of_nonneg_left he hr.le
    rw [mul_one,show r * ‖r⁻¹ • (x-u)-v‖ = ‖r • (r⁻¹ • (x-u)-v)‖ by
      rw [norm_smul,Real.norm_of_nonneg hr.le],smul_sub,smul_inv_smul₀ hr.ne',sub_sub] at ht
    exact ht

variable {F : Type} [NormedAddCommGroup F]

def Covers (s : Set F) (A : ℝ) (D : ℕ) :=
  (∀ y ∈ s, ‖y‖ ≤ A) ∧
  ∀ k : ℕ, ∃ T : Finset F, T.card ≤ 5^(D*(k+1)) ∧
    (∀ y ∈ T, y ∈ s) ∧ ∀ y ∈ s, ∃ v ∈ T, ‖y-v‖ ≤ A * (1/2:ℝ)^k

lemma cover_image (B : Set E) (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (f : E → F)
    (A : ℝ) (l : ℕ) (hn : ∀ x ∈ B, ‖f x‖ ≤ A)
    (hs : ∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B,
      ‖x-y‖ ≤ (1/2:ℝ)^(l*(k+1)) → ‖f x-f y‖ ≤ A*(1/2:ℝ)^k) :
    Covers (f '' B) A (Module.finrank ℝ E*(l+1)) := by
  classical
  refine ⟨by rintro _ ⟨x,hx,rfl⟩; exact hn x hx,fun k => ?_⟩
  let t := l*(k+1)
  let r := (1/2:ℝ)^(t+1)
  obtain ⟨S,hS,hc⟩ := dyadic E (t+1)
  let P := fun u => ∃ x ∈ B, ‖x-u‖ ≤ r
  let g := fun u => if h : P u then h.choose else 0
  have hg (u) (hu : u ∈ S.filter P) : g u ∈ B ∧ ‖g u-u‖ ≤ r := by
    have he := (mem_filter.mp hu).2
    simp only [g,dite_eq_left he]
    exact he.choose_spec
  refine ⟨(S.filter P).image (f ∘ g),?_,?_,?_⟩
  · refine card_image_le.trans ((card_filter_le _ _).trans (hS.trans ?_))
    rw [mul_assoc]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _
      (by unfold t; rw [add_mul]; omega))
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact ⟨_,(hg _ hu).1,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,he⟩ := hc x (hB x hx)
  have hm := mem_filter.mpr (show u ∈ S ∧ P u from ⟨hu,x,hx,he⟩)
  refine ⟨f (g u),mem_image.mpr ⟨u,hm,rfl⟩,hs k x hx (g u) (hg u hm).1 ?_⟩
  have hd := norm_sub_le_norm_sub_add_norm_sub x u (g u)
  rw [norm_sub_rev u] at hd
  have hh := (hg u hm).2
  change ‖x-g u‖ ≤ (1/2:ℝ)^t
  unfold r at hh
  rw [pow_succ] at he hh
  linarith

end LongTails.Proofs.PowerMarginNets
