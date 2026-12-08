import LongTails.Proofs.TunedSeparatorDynamics
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Proofs.TunedSeparatorDynamics

namespace LongTails.Proofs.TunedSeparatorHorizon

lemma common_increment (g c m α η : ℝ) (s : State) :
    (advance g c m α η s).x + (advance g c m α η s).z = s.x+s.z +
      2*m*(Real.sigmoid (-firstScore g c η s) + Real.sigmoid (-secondScore g c η s)) := by
  unfold advance firstScore secondScore
  ring

lemma small_delay {g c m α η L : ℝ} (hg : 0 < g) (hc : 0 < c)
    (hm : 1/4 ≤ m) (hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1/64) (hη : 0 < η)
    (hweight : 4*α ≤ 2*m*Real.sigmoid (-L)) (t : ℕ) (ht : 8*η*g^2*α*t ≤ L) :
    rareScore g η (path g c m α η t) ≤ 0 := by
  let s := path g c m α η
  let A := fun j => (s j).x + (s j).z
  have inc (j : ℕ) : A (j+1) = A j + 2*m*(Real.sigmoid (-firstScore g c η (s j)) +
      Real.sigmoid (-secondScore g c η (s j))) := by
    dsimp only [A,s]
    rw [path_succ, common_increment]
  have hmono : Monotone A := monotone_nat_of_le_succ fun j => by
    rw [inc]; exact le_add_of_nonneg_right (mul_nonneg (by linarith)
      (add_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)))
  have zn (j : ℕ) : 0 ≤ (s j).z := by
    induction j with
    | zero => simp [s,path]
    | succ j ih =>
      change 0 ≤ (path g c m α η (j+1)).z
      rw [path_succ]
      exact add_nonneg ih (mul_nonneg hα.le (Real.sigmoid_nonneg _))
  have zend := (path_bounds (g := g) (c := c) (η := η) (by linarith : 0 ≤ m) hm'
    hα.le (by linarith : α ≤ 1) t).2
  change (s t).z ≤ _ at zend
  by_contra! hpos
  change 0 < (η*g^2)*(-(s t).x+3*(s t).z) at hpos
  have hx := (pos_of_mul_pos_right hpos (by positivity : 0 ≤ η*g^2))
  have hAt : A t < 4*α*t := by dsimp [A]; linarith
  have add (j : ℕ) (hj : j ≤ t) : A j + 4*α ≤ A (j+1) := by
    have hjx : (s j).x ≤ 4*α*t := by
      have hh := (hmono hj).trans hAt.le
      change (s j).x + (s j).z ≤ _ at hh
      linarith [zn j]
    have hsum : firstScore g c η (s j) + 2*secondScore g c η (s j) = 6*η*g^2*(s j).x := by
      unfold firstScore secondScore axial
      field_simp
      ring
    have hs : firstScore g c η (s j) ≤ L ∨ secondScore g c η (s j) ≤ L := by
      by_contra! hh
      nlinarith [mul_le_mul_of_nonneg_left hjx (by positivity : 0 ≤ 2*η*g^2)]
    have hmass : Real.sigmoid (-L) ≤ Real.sigmoid (-firstScore g c η (s j)) +
        Real.sigmoid (-secondScore g c η (s j)) := by
      rcases hs with h|h
      · linarith [Real.sigmoid_le (neg_le_neg h), Real.sigmoid_nonneg (-secondScore g c η (s j))]
      · linarith [Real.sigmoid_le (neg_le_neg h), Real.sigmoid_nonneg (-firstScore g c η (s j))]
    rw [inc]
    linarith [mul_le_mul_of_nonneg_left hmass (by linarith : 0 ≤ 2*m)]
  have lower (j : ℕ) (hj : j ≤ t) : 4*α*j ≤ A j := by
    induction j with
    | zero => simp [A,s,path]
    | succ j ih =>
      push_cast
      linarith [add j (by omega), ih (by omega)]
  linarith [lower t le_rfl]

lemma cumulative_rare {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hη : 0 ≤ η)
    (a b : ℕ) (hab : a ≤ b) :
    rareScore g η (path g c m α η b) ≤ rareScore g η (path g c m α η a) +
      4*η*g^2*α*(b-a : ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [path_succ, Nat.succ_sub hab, Nat.cast_succ]
    linarith [rare_increment (g := g) (c := c) hm hα hη (path g c m α η b)]

lemma large_delay {g c m α η : ℝ} (hg : 0 < g) (hc : 1/16 ≤ c)
    (hm : 1/4 ≤ m) (hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1/64)
    (hη : 0 < η) (hlarge : 8192 ≤ η*c) (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ 1/1048576) :
    (firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0) ∨
      rareScore g η (path g c m α η t) ≤ 0 := by
  have hc' : 0 < c := by linarith
  have hm₀ : 0 ≤ m := by linarith
  have hα₁ : α ≤ 1 := by linarith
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
  obtain ⟨hbad, hrare⟩ := prelude hm₀ hm' hα.le hα₁ hc' hη.le hlarge K hrec
  by_cases hearly : t < T
  · exact Or.inl (hbad t hearly)
  · right
    have htt : T ≤ t := by omega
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
    linarith

lemma fails {g c m α η : ℝ} (hg : 0 < g) (hc : 1/16 ≤ c)
    (hm : 1/4 ≤ m) (hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1/64)
    (hη : 0 < η) (t : ℕ)
    (ht : (t : ℝ)*α*g^2 ≤ 1/1048576 ∨ 8*η*g^2*α*t ≤ Real.log (1/(16*α))) :
    (firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0) ∨
      rareScore g η (path g c m α η t) ≤ 0 := by
  have hL : 1 ≤ Real.log (1/(16*α)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    refine Real.exp_one_lt_three.le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have small (ht' : 8*η*g^2*α*t ≤ Real.log (1/(16*α))) :=
    small_delay hg (by linarith : 0 < c) hm hm' hα hα' hη (L := Real.log (1/(16*α))) (by
      rw [Real.sigmoid_def, neg_neg, Real.exp_log (by positivity)]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      field_simp
      nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hα')]) t ht'
  rcases ht with h|h
  · by_cases hi : 8192 ≤ η*c
    · exact large_delay hg hc hm hm' hα hα' hη hi t h
    · right
      apply small
      have hs : η ≤ 131072 := by nlinarith [mul_le_mul_of_nonneg_left hc hη.le]
      nlinarith only [mul_le_mul_of_nonneg_left h hη.le, hs, hL]
  · exact Or.inr (small h)

end LongTails.Proofs.TunedSeparatorHorizon
