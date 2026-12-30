import LongTails.Proofs.LogisticWordVisitCount
import LongTails.Proofs.LogisticTargetEstimates
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.LogisticTargetDistance
open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.LogisticVisits
open LongTails.Proofs.SeparableLogisticCriticalGeometry

namespace LongTails.Proofs.LogisticTargetMisses

noncomputable def visitCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  let n := (p.n : ℕ)
  ⌈4*p.n*κ⌉₊+(K+⌊20*κ⌋₊+2*n).choose (2*n)+1

noncomputable def visitRate (p : Params) : ℝ :=
  256*((p.R/p.γ)^2)^3*visitCount p/p.ε^3/p.R^2

lemma visit_hit_of (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) {h : ℝ}
    (hh : 256*((p.R/p.γ)^2)^3*visitCount p/p.ε^3 ≤ h) :
    ∃ j ≤ visitCount p, loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hn : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  let κ := (p.R/p.γ)^2
  have hk : 0 < κ := by positivity
  let N := visitCount p
  let m := (p.n : ℝ)*p.ε/2
  let h₀ := 256*κ^3*N/p.ε^3
  let B := h/p.n
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  let n := (p.n : ℕ)
  let V := (K+⌊20*κ⌋₊+2*n).choose (2*n)
  let θ := m^2/(8*κ^2*p.n^2*N)
  have hN : N = ⌈4*(p.n : ℝ)*κ⌉₊+V+1 := rfl
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm : 0 < m := by positivity
  have hp₀ : 0 < h₀ := by positivity
  have hp : 0 < h := hp₀.trans_le hh
  have hB : 0 < B := by positivity
  have hθ : 0 < θ := by positivity
  by_contra! miss
  have hkN : 1 ≤ κ^3*N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) hN1
  have big : 4/p.ε ≤ h := by
    refine le_trans ?_ hh
    change 4/p.ε ≤ h₀
    dsimp only [h₀]
    rw [div_le_div_iff₀ hε (by positivity)]
    have e2 : p.ε^2 ≤ 1 := pow_le_one₀ hε.le hu.le
    nlinarith only [mul_le_mul_of_nonneg_right hkN hε.le, mul_le_mul_of_nonneg_left e2 hε.le, hε]
  obtain ⟨hmass, htotal⟩ := weight_before D hγ hε hu hm' big N fun t ht => miss t ht.le
  obtain ⟨u, hu₁, hs⟩ := row_separator D hγ
  let x := row D.val
  have hx := row_norm D hR
  have hg : 0 < p.γ/p.R := by positivity
  have hg2 : (p.γ/p.R)^2 = 1/κ := by dsimp only [κ]; field_simp
  change total x B N ≤ 2*p.n*κ at htotal
  have top : 2*(p.n : ℝ)*κ < 2^K*m := by
    have h := lt_growth (show 0 < 4*κ/p.ε by positivity) (by norm_num : (1:ℝ) < 2)
    have e : 2*(p.n : ℝ)*κ = 4*κ/p.ε*m := by dsimp only [m]; field_simp; ring
    rw [e]; exact mul_lt_mul_of_pos_right h hm
  have cap : 1/(B*θ) ≤ (p.γ/p.R)^2*m/4 := by
    have e : 1/((h₀/p.n)*θ) = (p.γ/p.R)^2*m/4 := by
      rw [hg2]; dsimp only [h₀,θ,m]; field_simp; ring
    rw [← e]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by positivity)) hθ.le)
  have rest : total x B N*((Fintype.card (Fin p.n):ℝ)*N*θ) ≤ (p.γ/p.R)^2*m^2/4 := by
    rw [Fintype.card_fin,hg2]
    calc
      _ ≤ 2*p.n*κ*((p.n : ℝ)*N*θ) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = _ := by dsimp only [θ]; field_simp; ring
  have rate : (p.γ/p.R)^2 ≤ 1 := by
    rw [hg2,div_le_iff₀ hk,one_mul]; exact hκ
  have tiny : θ ≤ 1/2 := by
    have high : 1 ≤ κ^2*p.n^2*N :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hκ) (one_le_pow₀ hn)) hN1
    change m ≤ 1/2 at hm'
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [high,pow_le_pow_left₀ hm.le hm' 2]
  have ctl : Control x u B θ (p.γ/p.R) m N :=
    ⟨hx,hu₁,hs,hg,rate,hB,hθ,tiny,hm,hmass,cap,rest⟩
  have small := visit_count ctl hκ hg2 (htotal.trans_lt top)
  rw [Fintype.card_fin] at small
  change (N:ℝ) ≤ 2*total x B N + V at small
  have e : (N : ℝ) = ⌈4*(p.n : ℝ)*κ⌉₊+V+1 := by exact_mod_cast hN
  linarith only [small,htotal,e,Nat.le_ceil (4*(p.n : ℝ)*κ)]

lemma visit_hit (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) :
    0 < visitRate p ∧
      ∃ j ≤ visitCount p, loss D.val ((step D.val (visitRate p))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hN : (1:ℝ) ≤ visitCount p := by exact_mod_cast (show 1 ≤ visitCount p from Nat.le_add_left 1 _)
  exact ⟨by unfold visitRate; positivity, visit_hit_of D hγ hε hu hm' hκ le_rfl⟩

end LongTails.Proofs.LogisticTargetMisses
