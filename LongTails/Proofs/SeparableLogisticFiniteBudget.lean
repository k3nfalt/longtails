import LongTails.Proofs.SeparableLogisticFiniteScale
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticFiniteScale

namespace LongTails.Proofs.SeparableLogisticFiniteBudget

noncomputable def count (p : Params) : ℕ :=
  let r := (p.n : ℕ)-1
  let g := p.γ/p.R
  if 2 ≤ r ∧ g ≤ 1/8 ∧ 24*((r : ℝ)*g)^2 ≤ 1 then
    let m := ⌊Real.log (1/(2*(p.n : ℝ)*p.ε))/(400*r*Real.log (4194304*r/g^2))⌋₊-1
    m^(r-1)
  else 0

lemma hard_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (t : ℕ) (ht : t ≤ count p) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  let r := (p.n : ℕ)-1
  let g := p.γ/p.R
  let W := 4194304*r/g^2
  let w := (p.n : ℝ)*p.ε
  let L := Real.log (1/(2*w))
  let C := 400*(r : ℝ)*Real.log W
  let m := ⌊L/C⌋₊-1
  have hn := p.n.pos
  have hn' : 0 < (p.n : ℝ) := by exact_mod_cast hn
  obtain ⟨hR,_⟩ := rows_scaled P hγ
  have hg : 0 < g := div_pos hγ hR
  unfold count at ht
  dsimp only at ht
  split at ht
  next h =>
    obtain ⟨hr,hg',hgeo⟩ := h
    change 2 ≤ r at hr
    rw [mul_assoc 2 (p.n : ℝ) p.ε] at ht
    change t ≤ m^(r-1) at ht
    have hh : r+1=(p.n : ℕ) := by dsimp only [r]; omega
    have hm : 0 < m := by
      by_contra! h
      have h₁ : m=0 := by omega
      rw [h₁,zero_pow (by omega : r-1 ≠ 0)] at ht
      omega
    have hρ : 2 ≤ (r : ℝ) := by exact_mod_cast hr
    have hW : 1 < W := by
      dsimp only [W]; rw [lt_div_iff₀ (sq_pos_of_pos hg)]
      nlinarith [pow_le_pow_left₀ hg.le hg' 2]
    have hC : 0 < C := mul_pos (by positivity) (Real.log_pos hW)
    have hF : 0 < ⌊L/C⌋₊ := by dsimp only [m] at hm; omega
    have hf := Nat.floor_le ((Nat.floor_pos.mp hF).trans' (by norm_num : (0:ℝ) ≤ 1))
    have hm' : m+1 ≤ ⌊L/C⌋₊ := by dsimp only [m]; omega
    have hcost := (le_div_iff₀ hC).mp ((Nat.cast_le.mpr hm').trans hf)
    have hw : 0 < w := by dsimp [w]; positivity
    have heq : W^(400*r*(m+1)) ≤ 1/(2*w) := by
      apply (Real.log_le_log_iff (pow_pos (by linarith) _) (by positivity)).mp
      rw [Real.log_pow]; push_cast
      change _ ≤ L
      dsimp only [C] at hcost
      push_cast at hcost; linarith only [hcost]
    have hac : w*W^(400*r*(m+1)) < 1 := by
      have hh := (le_div_iff₀ (by positivity)).mp heq
      nlinarith only [hh]
    let B := η*p.R^2/(p.n : ℝ)
    have hBp : 0 < B := by dsimp [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    obtain ⟨I,hI⟩ := hard hh hr hg hg' hgeo (by dsimp only [g]; field_simp) hR hε he m hm hac B hBp
    exact ⟨I,by simpa only [hη'] using hI t ht⟩
  next _ => exact hzero (by omega)

end LongTails.Proofs.SeparableLogisticFiniteBudget
