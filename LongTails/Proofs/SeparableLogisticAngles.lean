import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticComparator
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticAngles

lemma pair_margin {p : Params} (D : Instance p) (i j : Fin p.n) :
    2*p.γ ≤ ‖signed D.val i + signed D.val j‖ := by
  let e : Point p := EuclideanSpace.single (0 : Fin p.n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e,he⟩⟩
  have h : margin D.val ≤ ‖signed D.val i + signed D.val j‖/2 := by
    apply ciSup_le
    intro u
    have hlow (k : Fin p.n) : (⨅ j, ⟪u.val,signed D.val j⟫) ≤ ⟪u.val,signed D.val k⟫ :=
      ciInf_le (Finite.bddBelow_range _) k
    have hp := real_inner_le_norm u.val (signed D.val i+signed D.val j)
    rw [u.property, one_mul, inner_add_right] at hp
    linarith [hlow i, hlow j]
  linarith [D.property.1]

lemma pair_dot {p : Params} (D : Instance p) (hγ : 0 < p.γ) (i j : Fin p.n) :
    2*p.γ^2 - p.R^2 ≤ ⟪signed D.val i,signed D.val j⟫ := by
  have hs := pow_le_pow_left₀ (by positivity) (pair_margin D i j) 2
  rw [norm_add_sq_real] at hs
  have hi := pow_le_pow_left₀ (norm_nonneg _) ((norm_signed_le D.val i).trans_eq D.property.2) 2
  have hj := pow_le_pow_left₀ (norm_nonneg _) ((norm_signed_le D.val j).trans_eq D.property.2) 2
  nlinarith

lemma margin_self {p : Params} (D : Instance p) (hγ : 0 < p.γ) (i : Fin p.n) :
    p.γ^2 ≤ ⟪signed D.val i,signed D.val i⟫ := by
  have hn := pair_margin D i i
  rw [← two_smul ℝ, norm_smul] at hn
  norm_num at hn
  rw [real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ hγ.le (by linarith) 2

lemma initial_score {p : Params} (D : Instance p) {η : ℝ} (hη : 0 ≤ η) (hγ : 0 < p.γ)
    (hangle : p.R^2 ≤ 2*p.γ^2) (i : Fin p.n) :
    η*p.γ^2/(2*(p.n : ℝ)) ≤ ⟪step D.val η 0,signed D.val i⟫ := by
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hpair (j : Fin p.n) : 0 ≤ ⟪signed D.val j,signed D.val i⟫ := by linarith [pair_dot D hγ j i]
  have hsum := (margin_self D hγ i).trans (Finset.single_le_sum (fun j _ => hpair j) (Finset.mem_univ i))
  simp only [step, gradient, smul_neg, sub_neg_eq_add, zero_add, inner_zero_left, neg_zero,
    Real.sigmoid_zero, real_inner_smul_left, sum_inner, ← Finset.mul_sum]
  calc
    _ = η*((p.n : ℝ)⁻¹*((1/2)*p.γ^2)) := by ring
    _ ≤ _ := by gcongr; norm_num

lemma one_call {p : Params} (D : Instance p) (hε : 0 < p.ε) (he : p.ε < 1)
    (hγ : 0 < p.γ) (hangle : p.R^2 ≤ 2*p.γ^2) :
    let η := 2*(p.n : ℝ)*Real.log (1/p.ε)/p.γ^2
    loss D.val (step D.val η 0) ≤ p.ε := by
  let L := Real.log (1/p.ε)
  let η := 2*(p.n : ℝ)*L/p.γ^2
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hv (i : Fin p.n) : L ≤ ⟪step D.val η 0,signed D.val i⟫ := by
    apply le_trans _ (initial_score D hη hγ hangle i)
    dsimp [η]; field_simp; norm_num
  change loss D.val (step D.val η 0) ≤ _
  unfold loss
  rw [div_le_iff₀ hn]
  calc
    _ ≤ ∑ _i : Fin p.n, p.ε := by
      apply Finset.sum_le_sum
      intro i _
      have h := Real.log_le_sub_one_of_pos
        (show 0 < 1 + Real.exp (-⟪step D.val η 0,signed D.val i⟫) by positivity)
      have heq : Real.exp (-L) = p.ε := by rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1/p.ε),one_div,inv_inv]
      linarith [Real.exp_le_exp.mpr (neg_le_neg (hv i))]
    _ = _ := by simp [mul_comm]

end LongTails.Proofs.SeparableLogisticAngles
