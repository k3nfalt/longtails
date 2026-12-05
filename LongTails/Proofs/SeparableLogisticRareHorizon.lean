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
  let K := ⌊c/(384*g^2)⌋₊
  let T := 3*K+1
  have hden : 0 < 384*g^2 := by positivity
  have hk := Nat.floor_le (show 0 ≤ c/(384*g^2) by positivity)
  have hk' := Nat.lt_floor_add_one (c/(384*g^2))
  change (K : ℝ) ≤ _ at hk
  change _ < (K : ℝ)+1 at hk'
  rw [le_div_iff₀ hden] at hk
  rw [div_lt_iff₀ hden] at hk'
  have hrec : 128*g^2*(3*K : ℕ) ≤ c := by push_cast; linarith
  have hburn : 1/6144 ≤ g^2*(T : ℝ) := by
    dsimp only [T]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg K : (0:ℝ) ≤ K) (sq_nonneg g)]
  have hlarge : 8192 ≤ η*c := by
    nlinarith [mul_le_mul_of_nonneg_left hc hη.le]
  obtain ⟨hbad, hrare⟩ := prelude hm₀ hm' hα.le hα₁ hc' hη.le hlarge K hrec
  by_cases hearly : t < T
  · have htail : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h := risk_ge_misclassified hm₀ hα.le _ (hbad t hearly)
    nlinarith [mul_le_mul_of_nonneg_left htail hm₀]
  · have htt : T ≤ t := by omega
    have hh := cumulative_rare (g := g) (c := c) hm₀ hα.le hη.le T t htt
    have hmα : 3/16 ≤ m-4*α := by linarith
    have hcst : 1/32768 ≤ g^2*(T : ℝ)*(m-4*α) := by
      nlinarith [mul_le_mul hburn hmα (by norm_num : (0:ℝ) ≤ 3/16)
        (show 0 ≤ g^2*(T : ℝ) by positivity)]
    change rareScore g η (path g c m α η T) ≤ -(η*g^2*(T:ℝ)*(m-4*α)) at hrare
    have htime : ((t-T : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t T
    have hafter : η/65536 ≤ -rareScore g η (path g c m α η t) := by
      nlinarith only [hh, hrare, mul_le_mul_of_nonneg_left hcst hη.le,
        mul_le_mul_of_nonneg_left ht hη.le,
        mul_le_mul_of_nonneg_left htime (show 0 ≤ η*g^2*α by positivity), hη]
    have htarget : ε < α*(η/65536) := by
      nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge hsmall) hα, hr,
        mul_pos hα (lt_of_lt_of_le zero_lt_one hL)]
    exact htarget.trans_le ((mul_le_mul_of_nonneg_left hafter hα.le).trans (risk_ge_rare hm₀ hα.le _))

end LongTails.Proofs.SeparableLogisticRareHorizon
