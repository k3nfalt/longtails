import LongTails.Proofs.BatchedOrderTangent
import LongTails.Proofs.BatchedOrderFrame

open Finset OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.BatchedOrderSeparation

open BatchedOrderStencil

lemma separation {d : ℕ} {x z y g : Pt d} (f : Pt d → ℝ) {L R γ ρ κ ε : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hsmall : ε < L*R) (hnoise : 32768*κ*γ*R ≤ ε) (hrad : 64*L*ρ ≤ ε)
    (hxy : ‖x-y‖ ≤ 2*R) (hxz : ‖x-z‖ ≤ 2*R) (hzy : ‖y-z‖ ≤ 2*ρ)
    (hg : ‖g‖ ≤ L+γ) (hf : |f y-f z| ≤ L*‖y-z‖)
    (hs : f y + ⟪g,x-y⟫ - γ*‖x-y‖ ≤ f x) (hgap : f x + ε/2 < f z) :
    ⟪g,x-z⟫ < -ε/4 ∧ 4*κ*(6*γ) < ‖g‖ := by
  have hγR : γ*R ≤ κ*γ*R := by nlinarith only [mul_le_mul_of_nonneg_right hκ (mul_nonneg hγ hR.le)]
  have hγL : γ ≤ L := by apply le_of_mul_le_mul_right _ hR; nlinarith
  have h₂ : ⟪g,y-z⟫ ≤ (L+γ)*(2*ρ) := (real_inner_le_norm _ _).trans
    (mul_le_mul hg hzy (norm_nonneg _) (add_nonneg hL.le hγ))
  have hsum : ⟪g,x-z⟫ = ⟪g,x-y⟫ + ⟪g,y-z⟫ := by rw [←inner_add_right]; congr 1; abel
  have hneg : ⟪g,x-z⟫ < -ε/4 := by
    have h₁ := (abs_le.mp hf).1
    nlinarith only [h₂,hsum,hs,hgap,h₁,hγR,hnoise,hrad,hε,
      mul_le_mul_of_nonneg_right hγL hρ,
      mul_le_mul_of_nonneg_left hxy hγ,mul_le_mul_of_nonneg_left hzy hL.le]
  refine ⟨hneg,?_⟩
  have h₁ := (abs_real_inner_le_norm g (x-z)).trans (mul_le_mul_of_nonneg_left hxz (norm_nonneg g))
  have h₂' := (abs_le.mp h₁).1
  exact lt_of_mul_lt_mul_right (by nlinarith : (4*κ*(6*γ))*R < ‖g‖*R) hR.le

lemma reconstruction {L R κ ε γ N : ℝ} (hR : 0 < R) (hκ : 1 ≤ κ) (hγ : 0 ≤ γ)
    (hsmall : ε < L*R) (hn : 32768*κ*γ*R ≤ ε) (hN : 0 < N) (hK : 2048*κ*L*R ≤ ε*N)
    {g e : ℝ} (hg : g ≤ L+γ) (he : e ≤ 2*κ*(6*γ+2*g/N)) :
    e*(2*R) ≤ ε/8 := by
  have hγR : γ*R ≤ κ*γ*R := by nlinarith only [mul_le_mul_of_nonneg_right hκ (mul_nonneg hγ hR.le)]
  have hγL : γ ≤ L := by apply le_of_mul_le_mul_right _ hR; nlinarith
  have hterm : (8*κ*g*R)/N ≤ ε/128 := by
    apply (div_le_iff₀ hN).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show g ≤ 2*L by linarith) (mul_nonneg (by linarith : 0 ≤ κ) hR.le),hK]
  have h := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*R)
  have heq : 2*κ*(6*γ+2*g/N)*(2*R) = 24*κ*γ*R + (8*κ*g*R)/N := by ring
  rw [heq] at h
  have hp : 0 ≤ κ*γ*R := mul_nonneg (mul_nonneg (by linarith) hγ) hR.le
  linarith

lemma cut_strict {d : ℕ} {g r x z : Pt d} {β R ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hx : ‖x-z‖ ≤ 2*R) (hg : ⟪g,x-z⟫ < -ε/4) (he : ‖g-β • r‖*(2*R) ≤ ε/8) :
    ⟪r,x-z⟫ < 0 := by
  have h := (abs_real_inner_le_norm (g-β • r) (x-z)).trans
    ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans he)
  rw [inner_sub_left,real_inner_smul_left] at h
  exact neg_of_mul_neg_right (by linarith [(abs_le.mp h).1] : β*⟪r,x-z⟫ < 0) hβ.le

end LongTails.Proofs.BatchedOrderSeparation
