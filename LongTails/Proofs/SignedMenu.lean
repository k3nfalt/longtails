import LongTails.Proofs.SignedPair
import LongTails.Proofs.SignedChain
import LongTails.Proofs.SignedPower

noncomputable section

open Real LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedPair LongTails.Proofs.SignedWindow

namespace LongTails.Proofs.SignedMenu

def L (s : Supply) := 1 + (s.L + W * (1/(A/2)))
def M (s : Supply) := 2 + (W * s.M + W)

lemma L1 (s : Supply) : 1 ≤ L s := by
  have := s.hl
  have := wp
  have := ap
  unfold L
  exact le_add_of_nonneg_right (by positivity)

lemma M2 (s : Supply) : 2 ≤ M s := by
  have := s.hm
  have := wp
  unfold M
  exact le_add_of_nonneg_right (by positivity)

def slow {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) (j : Fin (slots k)) : Stage where
  space := Pair
  d := clock (sq_pos_of_pos ht) hk j

def fast (s : Supply) {t : ℝ} (ht : 0 < t) (j : Fin choices) : Stage where
  space := Lower.Pr s.E ℝ
  d := good s ht j

lemma slow_ok (s : Supply) {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) (j : Fin (slots k)) :
    Stage.ok (L s) (M s) (1/t^2) (slow ht hk j) := by
  refine ⟨⟨G_cvx.mono (L1 s),fun p => (G_norm p).trans (M2 s)⟩, ?_⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact one_div_le_one_div_of_le (sq_pos_of_pos ht)
    (le_mul_of_one_le_left (sq_nonneg t) h1)

lemma fast_ok (s : Supply) {t : ℝ} (ht : 0 < t) (j : Fin choices) :
    Stage.ok (L s) (M s) (1/t^2) (fast s ht j) := by
  have he := SignedCap.regular s.start wp ap
    (one_div_pos.mpr (mul_pos kp (sq_pos_of_pos ht))) j.val s.hl s.cvx s.bound
  refine ⟨⟨he.1.mono (le_add_of_nonneg_left zero_le_one), fun p =>
    (he.2 p).trans (le_add_of_nonneg_left (by norm_num))⟩, ?_⟩
  exact one_div_le_one_div_of_le (sq_pos_of_pos ht)
    (le_mul_of_one_le_left (sq_nonneg t) (by norm_num [K]))

def tickets (m : ℕ) := 24100 * m + 1

abbrev Options (m : ℕ) := Fin choices ⊕ Σ i : Fin (tickets m), Fin (slots (i.val+2))

def stage (s : Supply) {t : ℝ} (ht : 0 < t) {m : ℕ} : Options m → Stage
  | .inl j => fast s ht j
  | .inr ⟨i,j⟩ => slow ht (by omega : 2 ≤ i.val+2) j

lemma option_ok (s : Supply) {t : ℝ} (ht : 0 < t) {m : ℕ} (i : Options m) :
    Stage.ok (L s) (M s) (1/t^2) (stage s ht i) := by
  rcases i with j|⟨i,j⟩
  · exact fast_ok s ht j
  · exact slow_ok s ht _ j

def ticket (i : ℕ) : ℝ := 1/((i:ℝ)+1) - 1/((i:ℝ)+2)

lemma ticket_eq (i : ℕ) : ticket i = 1/(((i:ℝ)+1)*(i+2)) := by
  unfold ticket
  field_simp
  ring

lemma ticket_sum (n : ℕ) : (∑ i : Fin n, ticket i.val) = 1 - 1/((n:ℝ)+1) := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ticket]
    push_cast
    ring

def prob {m : ℕ} : Options m → ℝ
  | .inl _ => 1 / (2 * choices)
  | .inr ⟨i,_⟩ => ticket i.val / (2 * slots (i.val+2))

lemma prob_nn {m : ℕ} (i : Options m) : 0 ≤ prob i := by
  rcases i with j|⟨i,j⟩
  · rw [prob]; positivity
  · rw [prob, ticket_eq]; positivity

lemma prob_sum (m : ℕ) : (∑ i : Options m, prob i) ≤ 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have he (i : Fin (tickets m)) :
      (∑ j : Fin (slots (i.val+2)), prob (m := m) (.inr ⟨i,j⟩)) = ticket i.val / 2 := by
    simp only [prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : (0:ℝ) < slots (i.val+2) := by unfold slots; positivity
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div, ticket_sum]
  simp only [prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : (0:ℝ) < choices := by norm_num [choices]
  rw [show (choices:ℝ) * (1/(2*choices)) = 1/2 by field_simp]
  linarith [show (0:ℝ) ≤ 1 / (tickets m + (1:ℝ)) by positivity]

end LongTails.Proofs.SignedMenu
