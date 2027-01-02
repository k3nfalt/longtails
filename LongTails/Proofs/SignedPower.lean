import LongTails.Proofs.SignedPath
import LongTails.Proofs.SignedCap
import LongTails.Proofs.SignedNormalize

noncomputable section

open Real Lower LongTails.Proofs.SignedMellin
open LongTails.Proofs.SignedRelay LongTails.Proofs.SignedWindow
open LongTails.Proofs.SignedGate LongTails.Proofs.SignedNormalize
open LongTails.Proofs.SignedCap

namespace LongTails.Proofs.SignedPower

def K : ℝ := 1000000000000
def A : ℝ := 1000000
def W : ℝ := 8*K*A
def choices : ℕ := 8000003

lemma kp : 0 < K := by norm_num [K]
lemma ap : 0 < A := by norm_num [A]
lemma wp : 0 < W := by unfold W; exact mul_pos (mul_pos (by norm_num) kp) ap

lemma kp_power : A ≤ K^(3/5:ℝ) := by
  apply le_of_pow_le_pow_left₀ (show (5:ℕ) ≠ 0 by decide) (Real.rpow_nonneg kp.le _)
  rw [← Real.rpow_mul_natCast kp.le]
  norm_num [K, A]

structure Supply where
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  V : E → ℝ
  g : E → E
  L : ℝ
  M : ℝ
  ζ : ℝ
  hl : 0 ≤ L
  hm : 0 ≤ M
  hz : 0 < ζ
  tiny : ζ*A ≤ 1/100
  cvx : Cvx V g L
  bound : ∀ x, ‖g x‖ ≤ M
  start : V 0 = 0
  credit : ∀ l, variation l ≤ 1 → cost (3/5) l ≤ 1 → debt l ≤ ζ →
    l.sum - 1/(10*W^2) ≤ V (evalSteps g 0 l)

attribute [instance] Supply.group Supply.inner Supply.fin

lemma sum_bounds (l : List ℝ) : -debt l ≤ l.sum ∧ l.sum ≤ variation l := by
  induction l with
  | nil => simp [debt, variation]
  | cons u us ih =>
    simp only [debt, variation, List.map_cons, List.sum_cons] at *
    constructor <;> linarith [le_max_left (-u) 0, le_abs_self u]

lemma prefix_bounds {p l : List ℝ} (hp : p <+: l) :
    p.sum ≤ l.sum + debt l ∧ debt p ≤ debt l ∧ cost (3/5) p ≤ cost (3/5) l := by
  obtain ⟨s,rfl⟩ := hp
  have hh : 0 ≤ cost (3/5) s := List.sum_nonneg fun _ hx => by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    positivity
  rw [List.sum_append, show debt (p ++ s) = debt p + debt s by simp [debt],
    show cost (3/5) (p ++ s) = cost (3/5) p + cost (3/5) s by simp [LongTails.Proofs.SignedRelay.cost]]
  exact ⟨by linarith [(sum_bounds s).1, debt_nonneg p],
    le_add_of_nonneg_right (debt_nonneg s),le_add_of_nonneg_right hh⟩

lemma threshold {l : List ℝ} (hv : K * variation l ≤ A) (hn : K * debt l ≤ 1/100) :
    ∃ j : Fin choices, (∀ p : List ℝ, p <+: l → W * p.sum ≤ j.val*A) ∧
      (j.val+1)*A ≤ W * (l.sum + 1/K) := by
  have hl := mul_le_mul_of_nonneg_left (sum_bounds l).1 kp.le
  have hu := mul_le_mul_of_nonneg_left (sum_bounds l).2 kp.le
  let j := ⌈8*K*l.sum + 1⌉₊
  have h1 : 8*K*l.sum + 1 ≤ j := Nat.le_ceil _
  have h2 : (j:ℝ) < 8*K*l.sum + 1 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hj : j < choices := by
    unfold A at hv
    unfold choices
    exact_mod_cast (show (j:ℝ) < 8000003 by linarith)
  refine ⟨⟨j,hj⟩, ?_, ?_⟩
  · intro p hp
    have hh := mul_le_mul_of_nonneg_left (prefix_bounds hp).1 kp.le
    change W * p.sum ≤ (j:ℝ)*A
    unfold W
    linarith [mul_le_mul_of_nonneg_right (show 8*K*p.sum ≤ j by linarith) ap.le]
  · change ((j:ℝ)+1)*A ≤ _
    unfold W
    have hx : 8*K*A * (1/K) = 8*A := by have := kp; field_simp
    rw [mul_add]
    linarith [ap, mul_le_mul_of_nonneg_right h2.le ap.le]

def good (s : Supply) {t : ℝ} (ht : 0 < t) (j : Fin choices) : Device (Pr s.E ℝ) :=
  amplifier s.V s.g s.start wp ap (one_div_pos.mpr (mul_pos kp (sq_pos_of_pos ht))) j.val

lemma good_sends (s : Supply) {t : ℝ} (ht : 0 < t) {b : Block}
    (hb : fits t b) (h : price t s.ζ b ≤ A) :
    ∃ j : Fin choices, (good s ht j).sends b.gap b.jump := by
  have hh := sq_pos_of_pos ht
  have hk := kp
  have ht' := mul_pos kp hh
  have hm := mul_le_mul_of_nonneg_left h s.hz.le
  have ha := positive_jump ht s.hz hb (by linarith [s.tiny])
  obtain ⟨h1,h2,h3⟩ := invoice ht s.hz hb
  obtain ⟨_,_,hcost⟩ := costs ht kp b.gap hb.1
  let l := move (K*t^2) b.gap
  have hv : K * variation l ≤ A := by
    unfold l
    rw [scale_variation ht', show K * (variation b.gap / (K*t^2)) = variation b.gap / t^2 by
      field_simp]
    exact h1.trans h
  have hn : K * debt l ≤ s.ζ * A / 60 := by
    unfold l
    rw [scale_debt ht', show K * (debt b.gap / (K*t^2)) = debt b.gap / t^2 by field_simp]
    linarith [(fee_range t b.jump).1]
  have hc : cost (3/5) l ≤ 1 := by
    rw [show cost (3/5) l = _ from hcost, div_le_one (rpow_pos_of_pos kp _)]
    exact (h2.trans h).trans kp_power
  have hv' : variation l ≤ 1/100 := by unfold K A at hv; linarith
  have hn' : debt l ≤ s.ζ := by
    unfold K A at hn
    linarith [s.hz]
  obtain ⟨j,hpre,hpost⟩ := threshold hv (by linarith [s.tiny])
  refine ⟨j,amplify s.start wp ap (one_div_pos.mpr ht') j.val _ _ ?_ ?_ ?_ ?_⟩
  · rw [mul_comm, ← div_eq_mul_one_div, ← scale_variation ht']
    exact hv'
  · intro p hp
    have hu : move (K*t^2) p <+: l := hp.map _
    have hs := prefix_bounds hu
    exact s.credit _ ((subvar hu).trans (by linarith)) (hs.2.2.trans hc) (hs.2.1.trans hn')
  · intro p hp
    exact hpre (move (K*t^2) p) (hp.map _)
  · refine hpost.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) wp.le)
    field_simp
    exact ha

end LongTails.Proofs.SignedPower
