import LongTails.Proofs.LogisticNeighborOrbit

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor.Path

open scoped RealInnerProductSpace
open SeparableLogisticIncidence

variable {d : ℕ} {C : Chain d} (P : Path C) {β : ℝ}

def mean (C : Chain d) := ∑ i, C.μ i • v C i

def helper (C : Chain d) (β : ℝ) (z : Space (Site d)) :=
  β⁻¹ • ((2/C.h) • z - mean C) + (1/2:ℝ) • axis C

def shift (C : Chain d) (β : ℝ) := (C.h*β/4) • axis C

lemma initial (C : Chain d) (hb : 19/20 ≤ β) (z : Space (Site d)) :
    (C.h/2) • (mean C + β • helper C β z) = z + shift C β := by
  have hp : 0 < β := by linarith only [hb]
  rw [helper,smul_add β,smul_inv_smul₀ hp.ne',← add_assoc,add_sub_cancel,
    smul_add,smul_smul,smul_smul,smul_smul,shift]
  rw [show C.h/2*(2/C.h)=1 by field_simp [C.h_pos.ne'],one_smul]
  ring_nf

lemma shift_orth (C : Chain d) (β : ℝ) (i : Site d) : ⟪shift C β,v C i⟫ = 0 := by
  rw [shift,real_inner_smul_left,orth,mul_zero]

lemma mean_bound (C : Chain d) : ‖mean C‖ ≤ 1/32 := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans C.total
  rw [norm_smul,Real.norm_of_nonneg (C.mu_pos i).le]
  exact mul_le_of_le_one_right (C.mu_pos i).le (row_norm _ _)

lemma shifted_norm (hb : 19/20 ≤ β) (hb' : β ≤ 1) (t : ℕ) (ht : t ≤ P.J) :
    ‖P.χ t + shift C β‖ ≤ C.h^2/100+C.h := by
  apply (norm_add_le _ _).trans
  refine add_le_add (P.χ_norm _ ht) ?_
  have hp : 0 < β := by linarith only [hb]
  rw [shift,norm_smul,Real.norm_of_nonneg (div_nonneg
    (mul_nonneg C.h_pos.le hp.le) (by norm_num)),axis_norm,mul_one]
  linarith only [mul_le_of_le_one_right C.h_pos.le hb',C.h_pos]

lemma shifted_loose (hb : 19/20 ≤ β) (hb' : β ≤ 1) (t : ℕ) (ht : t ≤ P.J) :
    ‖P.χ t + shift C β‖ ≤ C.h^2/2 := by
  apply (P.shifted_norm hb hb' t ht).trans
  nlinarith only [C.h_min]

lemma helper_norm (hb : 19/20 ≤ β) (z : Space (Site d))
    (hz : ‖z - P.χ P.J‖ ≤ 1/8) : ‖helper C β z‖ ≤ 1 := by
  have hp : 0 < β := by linarith only [hb]
  have zl : ‖z‖ ≤ C.h/1000 + 1/8 := by
    rw [χ_end] at hz
    linarith only [norm_sub_norm_le z P.terminal, hz, P.terminal_norm]
  have hsmall : ‖(2/C.h) • z - mean C‖ ≤ 1/8 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num) C.h_pos.le),div_mul_eq_mul_div]
    have hu : 2*‖z‖/C.h ≤ 1/16 := (div_le_iff₀ C.h_pos).mpr (by linarith only [zl,C.h_min])
    linarith only [hu,mean_bound C]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),axis_norm,mul_one]
  have hu := (div_le_iff₀ hp).mpr
     (show ‖(2/C.h) • z - mean C‖ ≤ (1/2)*β by linarith only [hb,hsmall])
  linarith only [hu]

lemma helper_lip (C : Chain d) (hb : 19/20 ≤ β) (z w : Space (Site d)) :
    ‖helper C β z - helper C β w‖ ≤ 4/C.h * ‖z-w‖ := by
  have hp : 0 < β := by linarith only [hb]
  rw [helper,helper,add_sub_add_right_eq_sub,← smul_sub,sub_sub_sub_cancel_right,
     ← smul_sub,smul_smul,norm_smul,Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr hp.le) (div_nonneg (by norm_num) C.h_pos.le))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  field_simp [C.h_pos.ne',C.h_pos]
  linarith only [hb]

lemma χ_mean (t : ℕ) (ht : t ≤ P.J) : ⟪P.χ t, mean C⟫ ≤ 2*C.D := by
  rw [mean,inner_sum]
  apply le_trans _ (P.bound _ ht)
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_right,P.χ_score t ht]
  exact mul_le_mul_of_nonneg_right (C.hi i) (P.pos t ht i).le

lemma axis_mean (C : Chain d) : ⟪axis C, mean C⟫ = 0 := by
  simp [mean,inner_sum,real_inner_smul_right,orth]

lemma helper_center (hb : 19/20 ≤ β) (t : ℕ) (ht : t ≤ P.J) :
    C.h/10 ≤ ⟪P.χ t + shift C β, helper C β (P.χ P.J)⟫ := by
  have hp : 0 < β := by linarith only [hb]
  have le : -C.h/100 ≤ β⁻¹ * (2/C.h * ⟪P.χ t,P.χ P.J⟫ - ⟪P.χ t,mean C⟫) := by
    rw [← div_eq_inv_mul,le_div_iff₀ hp]
    have pos := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) C.h_pos.le)
      (P.χ_terminal t)
    linarith only [P.χ_mean t ht,C.d_eq,pos,mul_le_mul_of_nonneg_left hb C.h_pos.le,C.h_pos]
  have hz : ⟪axis C,P.χ P.J⟫ = 0 := by rw [real_inner_comm,χ_axis]
  rw [shift,helper,inner_add_left,real_inner_smul_left]
  simp only [inner_add_right,real_inner_smul_right,inner_sub_right,χ_axis,hz,axis_mean,
    real_inner_self_eq_norm_sq,axis_norm,one_pow,mul_zero,sub_zero,zero_add,add_zero]
  linarith only [le,mul_le_mul_of_nonneg_left hb C.h_pos.le,C.h_pos]

lemma helper_quiet (hb : 19/20 ≤ β) (hb' : β ≤ 1)
    (t : ℕ) (ht : t ≤ P.J) (y z : Space (Site d)) (hy : ‖y - P.χ t‖ ≤ 1/8)
    (hz : ‖z - P.χ P.J‖ ≤ 1/8) : C.h/16 ≤ ⟪y + shift C β, helper C β z⟫ := by
  have h₁ : ⟪P.χ t + shift C β,helper C β z⟫ - ⟪y + shift C β,helper C β z⟫ ≤ 1/8 := by
    rw [← inner_sub_left,add_sub_add_right_eq_sub]
    have ha := real_inner_le_norm (P.χ t - y) (helper C β z)
    rw [norm_sub_rev (P.χ t)] at ha
    exact ha.trans ((mul_le_of_le_one_right (norm_nonneg _) (P.helper_norm hb z hz)).trans hy)
  have h₂ : ⟪P.χ t + shift C β,helper C β (P.χ P.J)⟫ -
      ⟪P.χ t + shift C β,helper C β z⟫ ≤ C.h/200+1/2 := by
    rw [← inner_sub_right]
    apply (real_inner_le_norm _ _).trans
    rw [norm_sub_rev (helper C β (P.χ P.J))]
    have hu := mul_le_mul_of_nonneg_left hz (div_nonneg (by norm_num : (0:ℝ) ≤ 4) C.h_pos.le)
    have hm := (helper_lip C hb z (P.χ P.J)).trans hu
    apply (mul_le_mul (P.shifted_norm hb hb' t ht) hm (norm_nonneg _) (by have := C.h_pos; positivity)).trans
    apply le_of_eq
    field_simp [C.h_pos.ne']
    ring
  linarith only [h₁,h₂,P.helper_center hb t ht,C.h_min]

def separator (C : Chain d) := (C.c/C.s) • ∑ i, C.π i • v C i

lemma separator_score (C : Chain d) (i : Site d) : ⟪separator C,v C i⟫ = 1 := by
  rw [separator,real_inner_smul_left,sum_inner]
  simp only [real_inner_smul_left,gram,C.symm _ i,← mul_div_assoc,← Finset.sum_div,C.weighted]
  field_simp [C.s_pos.ne',C.c_pos.ne']

lemma separator_norm (C : Chain d) : ‖separator C‖^2 = C.c/C.s := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ⟪separator C,(C.c/C.s) • ∑ i, C.π i • v C i⟫ := rfl
    _ = _ := by
      simp only [real_inner_smul_right,inner_sum,separator_score,mul_one,C.sum]

lemma separator_orth (C : Chain d) : ⟪separator C,axis C⟫ = 0 := by
  rw [real_inner_comm,separator]
  simp [real_inner_smul_right,inner_sum,orth]

def witness (C : Chain d) := separator C + (4:ℝ) • axis C

lemma witness_norm (C : Chain d) : ‖witness C‖^2 = C.c/C.s + 16 := by
  rw [witness,norm_add_sq_real,real_inner_smul_right,separator_orth,
    separator_norm,norm_smul,axis_norm]
  norm_num

lemma witness_room (C : Chain d) : ‖witness C‖^2 + 1 ≤ 4/C.s := by
  rw [witness_norm]
  have h : 17 ≤ (4-C.c)/C.s := (le_div_iff₀ C.s_pos).mpr (by linarith only [C.s_le,C.c_le])
  rw [sub_div] at h
  linarith only [h]

lemma witness_score (C : Chain d) (i : Site d) : ⟪witness C,v C i⟫ = 1 := by
  rw [witness,inner_add_left,separator_score,real_inner_smul_left,orth,mul_zero,add_zero]

lemma witness_mean (C : Chain d) : ⟪witness C,mean C⟫ ≤ 1/32 := by
  simp only [mean,inner_sum,real_inner_smul_right,witness_score,mul_one]
  exact C.total

lemma witness_terminal : 0 ≤ ⟪witness C,P.χ P.J⟫ := by
  rw [witness,separator,inner_add_left,real_inner_smul_left,sum_inner,real_inner_smul_left,
    real_inner_comm (P.χ P.J) (axis C),χ_axis,mul_zero,add_zero]
  refine mul_nonneg (div_pos C.c_pos C.s_pos).le (Finset.sum_nonneg fun i _ => ?_)
  rw [real_inner_smul_left,real_inner_comm,P.χ_score _ le_rfl]
  exact mul_nonneg (C.pos i).le (P.pos _ le_rfl i).le

lemma witness_helper (hb : 19/20 ≤ β) (z : Space (Site d))
    (hz : ‖z - P.χ P.J‖ ≤ 1/8) : 1 ≤ ⟪witness C,helper C β z⟫ := by
  have hp : 0 < β := by linarith only [hb]
  have hnorm : ‖witness C‖ ≤ C.h := by
    apply (sq_le_sq₀ (norm_nonneg _) C.h_pos.le).mp
    have h4 := (div_le_iff₀ C.s_pos).mpr (show 4 ≤ 4*C.h*C.s by nlinarith only [C.s_min])
    nlinarith only [witness_room C,h4,C.h_min]
  have hl : -C.h/8 ≤ ⟪witness C,z⟫ := by
    have h := real_inner_le_norm (witness C) (P.χ P.J-z)
    rw [inner_sub_right,norm_sub_rev (P.χ P.J)] at h
    linarith only [P.witness_terminal,h,mul_le_mul hnorm hz (norm_nonneg _) C.h_pos.le]
  have hm : -1 ≤ β⁻¹ * (2/C.h * ⟪witness C,z⟫ - ⟪witness C,mean C⟫) := by
    have h₁ := mul_le_mul_of_nonneg_left hl (div_nonneg (by norm_num : (0:ℝ) ≤ 2) C.h_pos.le)
    rw [show 2/C.h * (-C.h/8) = -(1/4:ℝ) by field_simp [C.h_pos.ne']; ring] at h₁
    rw [← div_eq_inv_mul,le_div_iff₀ hp]
    linarith only [h₁,witness_mean C,hb]
  have he : ⟪witness C,axis C⟫ = 4 := by
    rw [witness,inner_add_left,separator_orth,real_inner_smul_left,
      real_inner_self_eq_norm_sq,axis_norm]
    norm_num
  rw [helper,inner_add_right,real_inner_smul_right,real_inner_smul_right,he,
    inner_sub_right,real_inner_smul_right]
  linarith only [hm]

end LongTails.Proofs.LogisticNeighbor.Path
