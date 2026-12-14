import LongTails.Proofs.LogisticNeighborReach
import LongTails.Proofs.LogisticNeighborPadding

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution SeparableLogisticIncidence

lemma realize {d : ℕ} {p : Params} (C : Chain d) {J : ℕ}
    (copies : Site d → ℕ) (b : ℕ) (hc : ∀ i, 0 < copies i)
    (hn : (∑ i, copies i)+b+1 = (p.n : ℕ)) (hm : ∀ i, C.μ i=(copies i:ℝ)/(p.n:ℝ))
    (hb : 19/20 ≤ (b:ℝ)/(p.n:ℝ)) (hb' : (b:ℝ)/(p.n:ℝ) ≤ 1)
    (P : Reach C ((b:ℝ)/(p.n:ℝ)) (target C) J)
    {η : ℝ} (hh : C.h=η*p.R^2) (hs : C.s=4/(p.R/p.γ)^2)
    (rp : 0<p.R) (gp : 0<p.γ) (he : p.ε<C.B/(100*C.h)) :
    ∃ I : Instance p, ∀ t ≤ J, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let β := (b:ℝ)/(p.n:ℝ)
  have bp : 0 < β := by change 19/20 ≤ β at hb; linarith
  have bnat : 0 < b := by
    by_contra! hb0
    have : b = 0 := by omega
    simp [β,this] at bp
  obtain ⟨x,hx,_⟩ := P.hit (target_mem C).total
  have near := P.first x hx
  let a := helper C β x
  let rows : Site d ⊕ Unit → Space (Site d) := Sum.elim (v C) (fun _ => a)
  let count : Site d ⊕ Unit → ℕ := Sum.elim copies (fun _ => b)
  let z : ℕ → State d := fun t => Nat.casesOn t 0 (orbit C β x)
  have z0 : z 0 = 0 := rfl
  have zn (t : ℕ) : z (t+1) = orbit C β x t := rfl
  have room : ‖witness C‖^2 + 1 ≤ (p.R/p.γ)^2 := by
    have hw := witness_room C
    rwa [hs,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)] at hw
  refine realize_grouped rp gp count rows (Sum.rec hc (fun _ => bnat)) ?_ ?_ ?_
    (witness C) ?_ room hh z z0 ?_ ?_
  · simpa only [count,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique] using hn
  · rintro (i|_)
    · exact row_norm C i
    · exact P.front.helper_norm hb x near
  · obtain ⟨i,hi⟩ := unit_row C
    exact ⟨Sum.inl i,hi⟩
  · rintro (i|_)
    · exact (witness_score C i).ge
    · exact P.front.witness_helper hb hb' x near
  · intro t ht
    simp only [Fintype.sum_sum_type,rows,count,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique,← hm,← add_assoc]
    cases t with
    | zero =>
      rw [z0,zn,show orbit C β x 0 = x from rfl]
      simp only [inner_zero_left,neg_zero,Real.sigmoid_zero,zero_add]
      rw [← initial C hb x,smul_add,mean,Finset.smul_sum,smul_smul]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
        congr 1
        ring
      · change (C.h*β*(2:ℝ)⁻¹) • a = (C.h/2 * β) • a
        congr 1
        ring
    | succ k =>
      rw [zn,zn,orbit_succ]
      rfl
  · intro t ht
    cases t with
    | zero =>
      refine ⟨Sum.inr (),he.trans_le ?_⟩
      rw [z0,inner_zero_left,neg_zero,Real.sigmoid_zero]
      change C.B/(100*C.h) ≤ β*(2:ℝ)⁻¹
      apply (div_le_iff₀ (mul_pos (by norm_num) C.h_pos)).mpr
      change 19/20 ≤ β at hb
      nlinarith only [C.b_small,C.d_eq,C.h_pos,mul_le_mul_of_nonneg_right hb C.h_pos.le]
    | succ k =>
      obtain ⟨i,hi⟩ := P.misses x hx k ht
      refine ⟨Sum.inl i,he.trans_le ?_⟩
      simp only [rows,count,Sum.elim_inl,← hm,zn]
      exact hi

end LongTails.Proofs.LogisticNeighbor
