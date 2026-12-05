import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticEntrance

lemma enters {p : Params} (D : Instance p) (hγ : 0 < p.γ) (h : ℝ) (hlarge : (p.n : ℝ) ≤ h) :
    ∃ j ≤ ⌊2112*(p.R/p.γ)^2*h⌋₊,
      h*loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ 1/8 := by
  obtain ⟨hR,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hh : 0 < h := hn.trans_le hlarge
  let B := h/(p.n : ℝ)
  let m := (p.n : ℝ)/(16*h)
  let g := p.γ/(2*p.R)
  let K := ⌊2112*(p.R/p.γ)^2*h⌋₊+1
  have hB : 0 < B := div_pos hh hn
  have hm : 0 < m := div_pos hn (by positivity)
  have hg : 0 < g := by dsimp [g]; positivity
  have hBm : 2 ≤ 32*(B*m) := by dsimp [B,m]; field_simp; norm_num
  have heta : B*(p.n : ℝ)/p.R^2=h/p.R^2 := by dsimp [B]; rw [div_mul_cancel₀ _ hn.ne']
  by_contra! hf
  have hpre (t : ℕ) (ht : t < K) : m ≤ ∑ i,weight x B t i := by
    have ht' := hf t (show t ≤ ⌊2112*(p.R/p.γ)^2*h⌋₊ by change t < _+1 at ht; omega)
    rw [← heta,path_scaled D.val x hR.ne' hr B t] at ht'
    unfold loss at ht'
    simp_rw [score_scaled D.val x hR.ne' hr B] at ht'
    have hf' : (Fintype.card (Fin p.n) : ℝ)*(1/(8*h)) <
        ∑ i,Real.log (1+Real.exp (-(B*⟪point x B t,x i⟫))) := by
      rw [Fintype.card_fin]; rw [← mul_div_assoc] at ht'
      rw [lt_div_iff₀ hn] at ht'
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith
    have hx' := mass_of_failure x B (1/(8*h)) t hf'
    rw [Fintype.card_fin] at hx'
    have hm₁ : m ≤ 1/2 := by dsimp [m]; rw [div_le_iff₀ (by positivity)]; linarith
    have he : (p.n : ℝ)*(1/(8*h))/2=m := by dsimp [m]; ring
    simpa only [he,min_eq_right hm₁] using hx'
  have htotal := total_bound_factor (c := 32) x u B hg hu hs hx hm hB (by norm_num) hBm K hpre
  rw [Fintype.card_fin] at htotal
  have htimes := (total_duration x B m K hpre).trans htotal
  have hi : (K : ℝ) ≤ 2112*(p.R/p.γ)^2*h := by
    apply ((le_div_iff₀ hm).mpr htimes).trans_eq
    dsimp only [m,g]; field_simp; ring
  have hl := Nat.lt_floor_add_one (2112*(p.R/p.γ)^2*h)
  exact (not_lt_of_ge hi) (by simpa [K] using hl)

end LongTails.Proofs.SeparableLogisticEntrance
