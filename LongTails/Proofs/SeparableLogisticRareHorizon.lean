import LongTails.Proofs.SeparableLogisticRareDynamics

open LongTails.Proofs.SeparableLogisticRareDynamics

namespace LongTails.Proofs.SeparableLogisticRareHorizon

lemma cumulative_rare {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hη : 0 ≤ η)
    (a b : ℕ) (hab : a ≤ b) :
    rareScore g η (path g c m α η b) ≤ rareScore g η (path g c m α η a) +
      4*η*g^2*α*(b-a : ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [path_succ, Nat.succ_sub hab, Nat.cast_succ]
    linarith [rare_increment (g := g) (c := c) hm hα hη (path g c m α η b)]

lemma risk_ge_rare {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (s : State) :
    α*(-rareScore g η s) ≤ risk g c m α η s := by
  unfold risk
  linarith [mul_le_mul_of_nonneg_left (neg_le_softplus (rareScore g η s)) hα,
    mul_nonneg hm (softplus_nonneg (firstScore g c η s)),
    mul_nonneg hm (softplus_nonneg (secondScore g c η s))]

lemma risk_ge_misclassified {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (s : State)
    (h : firstScore g c η s ≤ 0 ∨ secondScore g c η s ≤ 0) : m/2 ≤ risk g c m α η s := by
  have h₀ := softplus_tail (L := 0) le_rfl
  rw [neg_zero, Real.exp_zero] at h₀
  have h₁ := mul_nonneg hm (softplus_nonneg (firstScore g c η s))
  have h₂ := mul_nonneg hm (softplus_nonneg (secondScore g c η s))
  have h₃ := mul_nonneg hα (softplus_nonneg (rareScore g η s))
  unfold risk
  rcases h with h | h <;> linarith [mul_le_mul_of_nonneg_left (h₀.trans (softplus_anti h)) hm]

lemma hard_horizon {g c m α η L ε : ℝ} (hg : 0 < g) (hc : 1/16 ≤ c)
    (hm : 1/4 ≤ m) (hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1/64)
    (hη : 0 < η) (hL : 1 ≤ L) (hacc : ε < m*(Real.exp (-L)/2))
    (hr : 4*ε ≤ α*L) (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ 1/1073741824) :
    ε < risk g c m α η (path g c m α η t) := by
  have hc' : 0 < c := by linarith
  have hm₀ : 0 ≤ m := by linarith
  have hα₁ : α ≤ 1 := by linarith
  have hs : 0 ≤ (t : ℝ)*α*g^2 := by positivity
  by_cases hsmall : η ≤ 8388608*L
  · by_contra! hhit
    have hh := small_step_cost hc' hm₀ hm' hα hα₁ hη.le (by linarith) hacc hr t hhit
    nlinarith only [hh, hL, mul_le_mul_of_nonneg_right hsmall hs,
      mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 8388608*L)]
  by_contra! hhit
  have hk : 8192 ≤ η*c := by nlinarith [mul_le_mul_of_nonneg_left hc hη.le]
  have hrisk := (risk_ge_rare hm₀ hα.le (path g c m α η t)).trans hhit
  have hrare : -(L/4) ≤ rareScore g η (path g c m α η t) := by
    apply (le_of_mul_le_mul_left ?_ hα)
    nlinarith only [hrisk, hr]
  have hbad := common_failure_of_rare hg hm₀ hm' hα.le hα₁ hc' hη hk t (by linarith)
    (show -(η*c/128) ≤ _ by nlinarith [mul_le_mul_of_nonneg_left hc hη.le])
  have htail : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [risk_ge_misclassified hm₀ hα.le _ hbad, mul_le_mul_of_nonneg_left htail hm₀]

end LongTails.Proofs.SeparableLogisticRareHorizon
