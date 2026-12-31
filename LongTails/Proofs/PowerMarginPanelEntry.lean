import LongTails.Proofs.PowerMarginPanelBank

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

structure Entry (k d : ℕ) where
  P : Memory k d
  J : Finset (Fin k)
  b : ℝ

namespace Entry

variable (e : Entry k d) {L α : ℝ} {x : Point d} {G : Grid k d}

noncomputable def nextMem (x : Point d) := store e.P x e.J

noncomputable def slot (L : ℝ) : Slot L k :=
  if e.J = ∅ then none else some (encode L e.b,⟨e.J.card,
    Nat.lt_succ_of_le (by simpa using e.J.card_le_univ)⟩)

def fits (L α : ℝ) (x : Point d) (G : Grid k d) :=
  e.J = ∅ ∨ L^8 ≤ (e.J.card:ℝ) ∧ |e.b| ≤ exp (2*L) ∧
    (∀ i ∉ e.J, ⟪x,G i⟫ ≤ e.b) ∧
    ∀ i ∈ e.J, 32 ≤ ‖rem e.P x i‖*exp (8*L) ∧
      |⟪x,G i⟫-e.b| ≤ α/2*‖rem e.P x i‖

lemma cardinal (L : ℝ) : sizeOfSlot (e.slot L) = e.J.card := by
  by_cases h : e.J = ∅ <;> simp [slot,h,sizeOfSlot]

lemma cheap (hL : 2^10 ≤ L) (h : e.fits L α x G) :
    fee L (e.slot L) * (2^21*(8*L)^2) ≤ (e.J.card:ℝ) := by
  rcases h with h|h
  · simp [slot,h,fee]
  have hl : 0 < L := by linarith
  have hne : e.J ≠ ∅ := by
    intro h'
    have he := h.1
    rw [h',card_empty,Nat.cast_zero] at he
    exact (not_lt.mpr he) (by positivity)
  simp only [slot,ite_eq_right hne,fee]
  refine le_trans ?_ h.1
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^10) hL 5
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ L^3),
    (by positivity : (0:ℝ) < L^3)]

lemma low (hL : 1 ≤ L) (h : e.fits L α x G) (i) (hi : i ∉ e.J) :
    ⟪line (e.slot L) x,G i⟫ ≤ level (e.slot L) := by
  by_cases hz : e.J = ∅
  · simp [slot,hz,line,level]
  obtain ⟨_,hb,ht,_⟩ := h.resolve_left hz
  simp only [slot,ite_eq_right hz,line,level]
  exact (ht i hi).trans (sub_nonneg.mp (encode_error hL hb).1)

lemma same (L : ℝ) (i) (hi : i ∈ e.J) : line (e.slot L) x = x := by
  simp [slot,ne_empty_of_mem hi,line]

lemma high (hL : 1 ≤ L) (ha : exp (-(2*L)) ≤ α) (h : e.fits L α x G) (i) (hi : i ∈ e.J) :
    32 ≤ ‖rem e.P x i‖*exp (8*L) ∧
    |⟪x,G i⟫-level (e.slot L)| ≤ α*‖rem e.P x i‖ := by
  have hz := ne_empty_of_mem hi
  obtain ⟨_,hb,_,ht⟩ := h.resolve_left hz
  obtain ⟨h₁,h₂⟩ := ht i hi
  have hm : exp (-10*L) ≤ α/2*‖rem e.P x i‖ := by
    apply le_of_mul_le_mul_right _ (exp_pos (8*L))
    rw [←exp_add,show -10*L+8*L = -(2*L) by ring,mul_assoc]
    nlinarith [exp_pos (-(2*L))]
  refine ⟨h₁,?_⟩
  simp only [slot,ite_eq_right hz,level]
  obtain ⟨he,hf⟩ := encode_error hL hb
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith

end Entry

end LongTails.Proofs.PowerMarginPanel
