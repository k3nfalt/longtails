import LongTails.Proofs.SeparableLogisticSparseBlock

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticSparseBlock
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSparseDepth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma depth (x : ι → E) {B θ m C δ : ℝ} (T K F : ℕ) (hx : ∀ i,‖x i‖ ≤ 1)
    (hC : 1 ≤ C) (hθ : 0 < θ) (hB : 0 < B) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hsmall : 64*C*δ ≤ 1) (hτ : 1/(B*θ) ≤ δ*m)
    (hghost : (1+C)*((Fintype.card ι : ℝ)*T*θ) ≤ m/8)
    (hmass : ∀ t < T,m ≤ ∑ i,weight x B t i)
    (hgrowth : total x B T < (1+δ)^K*m)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hT : σ F ≤ T)
    (hfeas : ∀ k ≤ F,∀ i,0 ≤ ⟪point x B (σ k),x i⟫)
    (r s : ℕ) (A : Finset ι) (u : E) (hr : ‖u‖^2 < (r : ℝ)/2)
    (hu : ‖u‖^2 ≤ C) (hsep : ∀ i ∈ A,1 ≤ ⟪u,x i⟫)
    (hend : s+(K+1)^r ≤ F)
    (hactive : ∀ t,σ s ≤ t → t < σ (s+(K+1)^r) → touch x B θ t ⊆ A) : False := by
  induction r generalizing s A u with
  | zero => simp only [Nat.cast_zero,zero_div] at hr; exact (sq_nonneg _).not_gt hr
  | succ r ih =>
    let L := (K+1)^r
    let f := fun j : ℕ => s+j*L
    let P := fun j : ℕ => total x B (σ (f j))-total x B (σ s)
    have hL : 0 < L := by dsimp only [L]; positivity
    have hf : StrictMono f := by
      intro i j hij
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hL) s
    have hfend : f (K+1)=s+(K+1)^(r+1) := by dsimp only [f,L]; ring
    have hst : σ s < σ (f 1) := hσ (by dsimp only [f]; omega)
    have hlast : σ (f (K+1)) ≤ T := (hσ.monotone (hfend ▸ hend)).trans hT
    have h₁ : m ≤ P 1 := by
      have h := total_mono x B (show σ s+1 ≤ σ (f 1) by omega)
      rw [total_succ] at h
      have hend' : σ (f 1) ≤ T := (hσ.monotone (hf.monotone (show 1 ≤ K+1 by omega))).trans hlast
      dsimp only [P]; linarith [hmass (σ s) (by omega)]
    have hend' : P (K+1) < (1+δ)^K*m := by
      have hnon : 0 ≤ total x B (σ s) := Finset.sum_nonneg (fun i _ => coeff_nonneg x B _ i)
      dsimp only [P]; linarith [total_mono x B hlast]
    obtain ⟨j,hj,hslow⟩ := slow_block hδ K h₁ hend'
    let a := f (j+1)
    let b := f (j+2)
    have hsa : σ s ≤ σ a := hσ.monotone (by dsimp only [a,f]; omega)
    have hab : σ a ≤ σ b := hσ.monotone (hf.monotone (by omega))
    have hb : b ≤ f (K+1) := hf.monotone (by omega)
    have hpre : m ≤ total x B (σ a)-total x B (σ s) := by
      dsimp only [P] at h₁
      linarith [total_mono x B (hσ.monotone (hf.monotone (show 1 ≤ j+1 by omega)))]
    have hslow' : total x B (σ b)-total x B (σ a) ≤ δ*(total x B (σ a)-total x B (σ s)) := by
      dsimp only [P] at hslow; exact (by dsimp only [a,b]; linarith only [hslow])
    have hbT := (hσ.monotone hb).trans hlast
    obtain ⟨u',hun,hsep'⟩ := subblock x u A (σ s) (σ a) (σ b) T hsa hab hbT hx hu hC hsep
      (hfeas s (by omega)) hθ hB hm hδ hsmall
      (fun k hk hk' => hactive k hk (hk'.trans_le (hσ.monotone (hfend ▸ hb)))) hpre hslow' hτ hghost
    have he : a+(K+1)^r=b := by dsimp only [a,b,f,L]; ring
    apply ih a (active x B θ (σ a) (σ b)) u' (by rw [Nat.cast_succ] at hr; linarith)
      (by linarith) hsep' (by rw [he]; exact hb.trans (hfend ▸ hend))
    intro k hk hk' i hi
    rw [he] at hk'
    exact (active_iff x B θ (σ a) (σ b) i).mpr ⟨k,hk,hk',hi⟩

end LongTails.Proofs.SeparableLogisticSparseDepth
