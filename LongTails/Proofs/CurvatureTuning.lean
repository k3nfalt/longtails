import LongTails.Setups.StochasticFullHessianSosp
import Mathlib.Tactic

set_option exponentiation.threshold 1024

namespace LongTails.Proofs.CurvatureTuning

open LongTails.Setups.StochasticFullHessianSosp

noncomputable section

def γ (p : Params) : ℝ := Real.sqrt (p.ρ * p.ε)
def D (p : Params) : ℝ := p.Δ * γ p / p.ε ^ 2
def b (p : Params) : ℝ := min (p.σ / p.ε) (p.τ / γ p)
def K (p : Params) : ℕ := ⌊D p / 2 ^ 388⌋₊
def B (p : Params) : ℕ := ⌊b p ^ 2 / 2 ^ 380⌋₊
def m (p : Params) : ℕ := Nat.log 2 p.d / 20
def M (p : Params) : ℕ := 2 ^ (16 * m p)
def r (p : Params) : ℝ := 10 * γ p / (2 ^ 133 * p.ε)
def a (p : Params) : ℝ := 2 ^ 133 * p.ε / r p
def limit (p : Params) : ℝ := D p * b p ^ 2 * Real.log p.d / 2 ^ 780

variable {p : Params} (hp : spec.valid p)
include hp

lemma basic : 0 < p.ρ ∧ 0 < p.ε ∧ 0 < p.Δ ∧ 0 < p.δ ∧ p.δ ≤ 1 / 2 ∧
    2 ^ 130 * γ p ≤ p.L ∧ 2 ^ 389 ≤ D p ∧ 2 ^ 191 ≤ b p ∧
    D p ^ 5 * b p ^ 3 ≤ p.d := hp

lemma positive : 0 < γ p ∧ 0 < r p ∧ 0 < a p ∧ 0 < D p ∧ 0 < b p := by
  obtain ⟨hρ, he, hd, _, _, _, _, hb, _⟩ := basic hp
  unfold a r D γ
  exact ⟨by positivity, by positivity, by positivity, by positivity, by linarith⟩

omit hp in
lemma rounding {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ ⌊x⌋₊ ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) + 1 ≤ 2 * x := by
  have hl := Nat.lt_floor_add_one x
  have hu := Nat.floor_le (show 0 ≤ x by linarith)
  exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ ⌊x⌋₊ by linarith), by linarith, by linarith⟩

lemma sizes : 1 ≤ K p ∧ 1 ≤ B p ∧ D p ≤ 2 ^ 389 * (K p : ℝ) ∧
    b p ^ 2 ≤ 2 ^ 381 * (B p : ℝ) ∧
    (K p : ℝ) + 1 ≤ D p / 2 ^ 387 ∧ (B p : ℝ) + 1 ≤ b p ^ 2 / 2 ^ 379 := by
  obtain ⟨_, _, _, _, _, _, hD, hb, _⟩ := basic hp
  have hb2 := pow_le_pow_left₀ (by positivity) hb 2
  have hk := rounding (show 2 ≤ D p / 2 ^ 388 by linarith)
  have ht := rounding (show 2 ≤ b p ^ 2 / 2 ^ 380 by linarith)
  unfold K B
  exact ⟨hk.1, ht.1, by linarith [hk.2.1], by linarith [ht.2.1], by linarith [hk.2.2],
    by linarith [ht.2.2]⟩

lemma dimension : 1 ≤ m p ∧ Real.log p.d ≤ 40 * (m p : ℝ) ∧
    D p ^ 3 * b p ^ 2 ≤ 2 ^ 14 * ((2 : ℝ) ^ m p) ^ 14 ∧
    1 ≤ (p.d : ℝ) ∧ 2 * K p * M p ≤ p.d := by
  obtain ⟨_, _, _, _, _, _, hD, hb, hd⟩ := basic hp
  have hb1 : 1 ≤ b p := by linarith
  have hD1 : 1 ≤ D p := by linarith
  have hb0 : 0 < b p := by linarith
  have hD0 : 0 < D p := by linarith
  have hX : D p ^ 5 ≤ p.d := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hb1)).trans hd
  have hd1 := (one_le_pow₀ hD1).trans hX
  have ht : (p.d : ℝ) < ((2 : ℝ) ^ (m p + 1)) ^ 20 := by
    rw [← pow_mul]
    have he : Nat.log 2 p.d + 1 ≤ (m p + 1) * 20 := by unfold m; omega
    exact_mod_cast lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.d)
      (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have hx : D p ≤ 16 * (2 ^ m p) ^ 4 := by
    have ht' : (p.d : ℝ) < ((2 ^ (m p + 1) : ℝ) ^ 4) ^ 5 := by rw [← pow_mul]; exact ht
    have hl := (pow_lt_pow_iff_left₀ hD0.le (by positivity) (by decide : 5 ≠ 0)).mp
      (hX.trans_lt ht')
    rw [pow_succ (2 : ℝ) (m p), mul_pow] at hl
    linarith
  have hm : 1 ≤ m p := by
    by_contra! he
    rw [show m p = 0 by omega] at hx
    norm_num at hx
    linarith
  have hl : Real.log p.d ≤ 40 * (m p : ℝ) := by
    have he := Real.log_le_log (by linarith) ht.le
    rw [Real.log_pow, Real.log_pow] at he
    push_cast at he
    have hm1 : (1 : ℝ) ≤ m p := by exact_mod_cast hm
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨_, _, _, _, hk, _⟩ := sizes hp
  refine ⟨hm, hl, ?_, hd1, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    calc
      _ = (D p) ^ 9 * b p ^ 6 := by ring
      _ ≤ (D p) ^ 10 * b p ^ 6 := by gcongr; norm_num
      _ = (D p ^ 5 * b p ^ 3) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (m p + 1)) ^ 40 := by
        rw [show 40 = 20 * 2 from rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (hd.trans ht.le) 2
      _ ≤ ((2 : ℝ) ^ (m p + 1)) ^ 42 := by exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)
      _ = _ := by rw [pow_succ (2 : ℝ) (m p)]; ring
  · have hKn : 2 * K p ≤ 2 ^ (m p * 4) := by
      have he : (2 : ℝ) * K p ≤ 2 ^ (m p * 4) := by
        rw [pow_mul]
        linarith
      exact_mod_cast he
    calc
      _ ≤ 2 ^ (m p * 4) * 2 ^ (16 * m p) := Nat.mul_le_mul_right _ hKn
      _ = 2 ^ (m p * 4 + 16 * m p) := (pow_add _ _ _).symm
      _ ≤ 2 ^ Nat.log 2 p.d := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
      _ ≤ _ := Nat.pow_log_le_self _ (by exact_mod_cast (show (p.d : ℝ) ≠ 0 by linarith))

lemma limit_nonneg : 0 ≤ limit p := by
  exact div_nonneg (mul_nonneg (mul_nonneg (positive hp).2.2.2.1.le (sq_nonneg _))
    (Real.log_nonneg (dimension hp).2.2.2.1)) (by positivity)

lemma enough {N : ℕ} (hN : (N : ℝ) ≤ limit p) :
    8 * (N : ℝ) ≤ K p * (m p : ℝ) * B p ∧
    8 * (N + 1 : ℝ) * K p * 2 ^ m p * (2 ^ 278 * ((K p : ℝ) + 1)) ≤ M p := by
  obtain ⟨hm, hl, hs, _, _⟩ := dimension hp
  obtain ⟨_, _, hk', hB', hk, _⟩ := sizes hp
  have h8 : 8 * (N : ℝ) ≤ K p * (m p : ℝ) * B p := by
    have h0 := (positive hp).2.2.2.1
    have : D p * b p ^ 2 * Real.log p.d ≤
        (2 ^ 389 * (K p : ℝ)) * (2 ^ 381 * (B p : ℝ)) * (40 * (m p : ℝ)) :=
      (mul_le_mul_of_nonneg_left hl (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hk' hB' (sq_nonneg _) (by positivity)) (by positivity))
    unfold limit at hN
    linarith [show 0 ≤ (K p : ℝ) * m p * B p by positivity]
  refine ⟨h8, ?_⟩
  let S := (2 : ℝ) ^ m p
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hm' : (m p : ℝ) ≤ S := by unfold S; exact_mod_cast (Nat.lt_two_pow_self).le
  obtain ⟨_, _, _, _, _, _, hD, hb, _⟩ := basic hp
  have hD1 : 1 ≤ D p := by linarith
  have hb1 : 1 ≤ b p ^ 2 := by nlinarith
  have hn : (N + 1 : ℝ) ≤ 2 * D p * b p ^ 2 * S := by
    have hx := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hb1) hS
    have hy := mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hm' (by norm_num)))
      (show 0 ≤ D p * b p ^ 2 from by have := (positive hp).2.2.2.1; positivity)
    unfold limit at hN
    linarith only [hN, hy, hx]
  have hK : (K p : ℝ) ≤ D p := by linarith
  have hc : 2 ^ 278 * ((K p : ℝ) + 1) ≤ D p / 2 ^ 100 := by linarith
  have hS0 : 0 < S := by linarith
  calc
    _ ≤ 8 * (2 * D p * b p ^ 2 * S) * D p * S * (D p / 2 ^ 100) := by gcongr
    _ = (D p ^ 3 * b p ^ 2) * S ^ 2 / 2 ^ 96 := by ring
    _ ≤ (2 ^ 14 * S ^ 14) * S ^ 2 / 2 ^ 96 := by gcongr
    _ ≤ S ^ 16 := by linarith [show 0 ≤ S ^ 16 by positivity]
    _ = M p := by unfold M S; push_cast; rw [mul_comm 16, pow_mul]

end
end LongTails.Proofs.CurvatureTuning
