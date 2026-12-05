import LongTails.Algorithms.SeparableLogisticUniformRates
import LongTails.Proofs.SeparableLogisticThreeMargin
import LongTails.Proofs.SeparableLogisticFiniteMass

namespace LongTails.Proofs.SeparableLogisticUniformExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticUniformRates
open LongTails.Proofs.SeparableLogisticExecution

lemma finite_formula {p : Params} (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε) :
    let g := p.γ/(2*p.R)
    let N := (p.n:ℝ)
    let m := min (1/2) (N*p.ε/2)
    let U := 2*N/g^2
    let K := ⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1
    let J := ⌊Real.log (U/max (N/2) (U*m))/Real.log (1+g^2/2)⌋₊+1
    ⌈2*U⌉₊+(⌈U⌉₊+1+J*(2*(K+1)^((p.n:ℕ)-2)))+1=finiteCount p := by
  let N := (p.n:ℝ)
  let g := p.γ/(2*p.R)
  let c := (p.R/p.γ)^2
  let m := min (1/2) (N*p.ε/2)
  let U := 2*N/g^2
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast p.n.pos
  have hc : 0 < c := sq_pos_of_pos (div_pos hR hγ)
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hg : g^2=1/(4*c) := by dsimp [g,c]; field_simp; ring
  have hU : U=8*N*c := by dsimp [U]; rw [hg]; field_simp; ring
  have hU' : 2*U=16*N*c := by rw [hU]; ring
  have hUp : 0 < U := by rw [hU]; positivity
  have hden : 1+g^2/2=1+1/(8*c) := by rw [hg]; ring
  have hcase : 1/m = max 2 (2/(N*p.ε)) ∧ U/m=16*c*max N (1/p.ε) := by
    by_cases h : 1 ≤ N*p.ε
    · have h' : 2/(N*p.ε) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have he' : 1/p.ε ≤ N := (div_le_iff₀ hε).mpr h
      simp only [m,min_eq_left (show (1:ℝ)/2 ≤ N*p.ε/2 by linarith),max_eq_left h',max_eq_left he',hU]
      constructor <;> ring
    · have h' : 2 ≤ 2/(N*p.ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      have he' : N ≤ 1/p.ε := (le_div_iff₀ hε).mpr (le_of_not_ge h)
      simp only [m,min_eq_right (show N*p.ε/2 ≤ 1/2 by linarith),max_eq_right h',max_eq_right he',hU]
      constructor <;> field_simp
      ring
  have hM : U/max (N/2) (U*m)=min (16*c) (max 2 (2/(N*p.ε))) := by
    have h₁ : U/(N/2)=16*c := by rw [hU]; field_simp; ring
    have h₂ : U/(U*m)=1/m := by field_simp
    rw [← hcase.1,← h₁,← h₂]
    by_cases h : N/2 ≤ U*m
    · rw [max_eq_right h,min_eq_right (div_le_div_of_nonneg_left hUp.le (by positivity) h)]
    · rw [max_eq_left (le_of_not_ge h),min_eq_left (div_le_div_of_nonneg_left hUp.le (by positivity) (le_of_not_ge h))]
  dsimp only
  change ⌈2*U⌉₊+(⌈U⌉₊+1+(⌊Real.log (U/max (N/2) (U*m))/Real.log (1+g^2/2)⌋₊+1)*
    (2*(⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1+1)^((p.n:ℕ)-2)))+1=_
  rw [hU',hM,hcase.2,hden,hU]
  rfl

lemma overhead {N c : ℝ} (hN : 1 ≤ N) (hc : 1 ≤ c) (J K r : ℕ) :
    ⌈16*N*c⌉₊+(⌈8*N*c⌉₊+1+J*(2*K^r))+1 ≤ ⌈32*N*c⌉₊+2*J*K^r := by
  have hNc : 1 ≤ N*c := one_le_mul_of_one_le_of_one_le hN hc
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ 16*N*c by positivity)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 8*N*c by positivity)
  have h₃ := Nat.le_ceil (32*N*c)
  have h : ⌈16*N*c⌉₊+⌈8*N*c⌉₊+2 ≤ ⌈32*N*c⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith only [h₁,h₂,h₃,hNc]
  have he : J*(2*K^r)=2*J*K^r := by ring
  omega

lemma finite_stopped {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    (hε : 0 < p.ε) (hn : 2 ≤ (p.n:ℕ)) :
    0 < finiteRate p ∧ loss D.val ((stoppedStep D.val (finiteRate p))^[finiteCount p] 0) ≤ p.ε := by
  have hN : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hm : 0 < min (1/2) ((p.n:ℝ)*p.ε/2) := lt_min (by norm_num) (by positivity)
  constructor
  · unfold finiteRate scale
    apply div_pos _ (sq_pos_of_pos hR); apply mul_pos _ hN
    exact (div_pos (by norm_num) hm).trans_le (le_max_left _ _)
  · have h := SeparableLogisticFiniteMass.reaches D hγ hε hn
    dsimp only at h
    have hcount := finite_formula hR hγ hε
    dsimp only at hcount
    rw [hcount] at h
    obtain ⟨j,hj,hh⟩ := h
    exact stopped_reaches _ _ hj.le hh

lemma three_stopped {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (hg : 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2) :
    0 < threeRate p ∧ loss D.val ((stoppedStep D.val (threeRate p))^[4096*(p.n:ℕ)+3] 0) ≤ p.ε := by
  have hN : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hm : 0 < min (1/2) ((p.n:ℝ)*p.ε/2) := lt_min (by norm_num) (by positivity)
  constructor
  · unfold threeRate
    apply div_pos _ (sq_pos_of_pos hR); apply mul_pos _ hN
    exact (div_pos (by norm_num) hm).trans_le (le_max_left _ _)
  · obtain ⟨j,hj,hh⟩ := SeparableLogisticThreeMargin.reaches D hγ hε hg
    exact stopped_reaches _ _ hj.le hh

end LongTails.Proofs.SeparableLogisticUniformExecution
