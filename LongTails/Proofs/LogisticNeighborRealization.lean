import LongTails.Proofs.LogisticNeighborHelper
import LongTails.Proofs.LogisticNeighborFixedPoint
import LongTails.Proofs.LogisticNeighborPadding

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution SeparableLogisticIncidence LogisticNeighbor.Path

lemma realize {d : ℕ} {p : Params} (C : Chain d) (P : Path C)
    (copies : Site d → ℕ) (b : ℕ) (hc : ∀ i, 0 < copies i)
    (hn : (∑ i, copies i)+b+1 = (p.n : ℕ)) (hm : ∀ i, C.μ i=(copies i:ℝ)/(p.n:ℝ))
    (hb : 19/20 ≤ (b:ℝ)/(p.n:ℝ)) (hb' : (b:ℝ)/(p.n:ℝ) ≤ 1)
    {η : ℝ} (hh : C.h=η*p.R^2) (hs : C.s=4/(p.R/p.γ)^2)
    (rp : 0<p.R) (gp : 0<p.γ) (he : p.ε<C.B/(100*C.h)) :
    ∃ I : Instance p, ∀ t ≤ P.J, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let β := (b:ℝ)/(p.n:ℝ)
  have bp : 0 < β := by change 19/20 ≤ β at hb; linarith
  have bnat : 0 < b := by
    by_contra! hb0
    have : b = 0 := by omega
    simp [β,this] at bp
  obtain ⟨y,close,step_y,risk_y⟩ := correct C P (v C) P.χ (shift C β) β (helper C β)
    (row_norm C) (fun i => by rw [gram,C.diag]) (shift_orth C β)
    P.χ_score P.χ_step bp.le hb' (P.shifted_loose hb hb') (P.helper_norm hb)
    (helper_lip C hb) (P.helper_quiet hb hb')
  let a := helper C β (y P.J)
  let rows : Site d ⊕ Unit → Space (Site d) := Sum.elim (v C) (fun _ => a)
  let count : Site d ⊕ Unit → ℕ := Sum.elim copies (fun _ => b)
  let z : ℕ → Space (Site d) := fun t => if t=0 then 0 else y (P.J+1-t) + shift C β
  have z0 : z 0 = 0 := by simp [z]
  have zn (t : ℕ) : z (t+1) = y (P.J-t) + shift C β := by simp [z]
  have room : ‖witness C‖^2 + 1 ≤ (p.R/p.γ)^2 := by
    have hw := witness_room C
    rwa [hs,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)] at hw
  refine realize_grouped rp gp count rows (Sum.rec hc (fun _ => bnat)) ?_ ?_ ?_
    (witness C) ?_ room hh z z0 ?_ ?_
  · simpa only [count,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique] using hn
  · rintro (i|_)
    · exact row_norm C i
    · exact P.helper_norm hb _ (close P.J le_rfl)
  · obtain ⟨i,hi⟩ := unit_row C
    exact ⟨Sum.inl i,hi⟩
  · rintro (i|_)
    · exact (witness_score C i).ge
    · exact P.witness_helper hb _ (close P.J le_rfl)
  · intro t ht
    simp only [Fintype.sum_sum_type,rows,count,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique,← hm,← add_assoc]
    cases t with
    | zero =>
      rw [z0,zn, Nat.sub_zero]
      simp only [inner_zero_left,neg_zero,Real.sigmoid_zero,zero_add]
      rw [← initial C hb,smul_add,mean,Finset.smul_sum,smul_smul]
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
      rw [zn,zn,show P.J-k=P.J-(k+1)+1 by omega]
      exact step_y (P.J-(k+1)) (by omega)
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
      refine ⟨Sum.inl (P.i (P.J-(k+1))),he.trans_le ?_⟩
      simp only [rows,count,Sum.elim_inl,← hm,zn,show P.J-k=P.J-(k+1)+1 by omega]
      exact risk_y (P.J-(k+1)) (by omega)

end LongTails.Proofs.LogisticNeighbor
