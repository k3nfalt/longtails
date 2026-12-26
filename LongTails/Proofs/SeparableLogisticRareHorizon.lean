import LongTails.Proofs.TunedSeparatorDynamics

open LongTails.Proofs.TunedSeparatorDynamics

namespace LongTails.Proofs.SeparableLogisticRareHorizon

noncomputable def softplus (s : ℝ) : ℝ := Real.log (1 + Real.exp (-s))

noncomputable def risk (g c m α η : ℝ) (s : State) : ℝ :=
  m * softplus (firstScore g c η s) + m * softplus (secondScore g c η s) +
    α * softplus (rareScore g η s)

lemma softplus_nonneg (s : ℝ) : 0 ≤ softplus s :=
  Real.log_nonneg (by linarith [Real.exp_pos (-s)])

lemma neg_le_softplus (s : ℝ) : -s ≤ softplus s := by
  calc
    _ = Real.log (Real.exp (-s)) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)

lemma softplus_anti {x y : ℝ} (h : x ≤ y) : softplus y ≤ softplus x :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg h)])

lemma softplus_tail {L : ℝ} (hL : 0 ≤ L) : Real.exp (-L) / 2 ≤ softplus L := by
  let z := Real.exp (-L)
  have hz : 0 < z := Real.exp_pos _
  have hz' : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+z by linarith))
  rw [Real.log_inv] at ht
  change z / 2 ≤ Real.log (1 + z)
  have hh : z / 2 ≤ 1 - (1+z)⁻¹ := by
    rw [← one_div, le_sub_comm, div_le_iff₀ (by linarith : 0 < 1+z)]
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz')]
  linarith

lemma risk_ge_rare {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (s : State) :
    α*(-rareScore g η s) ≤ risk g c m α η s := by
  unfold risk
  linarith [mul_le_mul_of_nonneg_left (neg_le_softplus (rareScore g η s)) hα,
    mul_nonneg hm (softplus_nonneg (firstScore g c η s)),
    mul_nonneg hm (softplus_nonneg (secondScore g c η s))]

lemma hard_horizon {g c m α η L ε : ℝ} (hc : 1/16 ≤ c) (hm : 0 ≤ m)
    (hα : 0 < α) (hη : 0 < η) (hL : 1 ≤ L) (hacc : ε < m*(Real.exp (-L)/2))
    (hr : 4*ε ≤ α*L) (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ 1/1073741824) :
    ε < risk g c m α η (path g c m α η t) := by
  by_contra! hit
  let s := path g c m α η t
  have hrare : -(L/4) ≤ rareScore g η s := by
    have low := (risk_ge_rare hm hα.le s).trans hit
    apply le_of_mul_le_mul_left _ hα
    linarith only [low,hr]
  have hu : 8*η*g^2*α*t+2*(L/4) ≤ max L (η/131072) := by
    have half := mul_le_mul_of_nonneg_left ht hη.le
    linarith only [half,hη,le_max_left L (η/131072),le_max_right L (η/131072)]
  have bad := common_ceiling (g := g) hc hm hα.le hη hL (by linarith) t hrare hu t le_rfl
  have cost (x : ℝ) (hx : x ≤ L) : ε < m*softplus x :=
    hacc.trans_le (mul_le_mul_of_nonneg_left ((softplus_tail (by linarith : 0 ≤ L)).trans
      (softplus_anti hx)) hm)
  have hf := mul_nonneg hm (softplus_nonneg (firstScore g c η s))
  have hs := mul_nonneg hm (softplus_nonneg (secondScore g c η s))
  have hz := mul_nonneg hα.le (softplus_nonneg (rareScore g η s))
  change risk g c m α η s ≤ ε at hit
  unfold risk at hit
  rcases bad with h | h
  · linarith only [hit,hs,hz,cost (firstScore g c η s) h]
  · linarith only [hit,hf,hz,cost (secondScore g c η s) h]

end LongTails.Proofs.SeparableLogisticRareHorizon
