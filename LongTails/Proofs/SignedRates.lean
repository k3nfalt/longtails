import LongTails.Proofs.SignedProfit
import LongTails.Proofs.SignedSelection

noncomputable section

open Real LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedMenu LongTails.Proofs.SignedMellin

namespace LongTails.Proofs.SignedRates

def base (s : Supply) := 2 + s.ζ / 3600
def ratio (s : Supply) := 4 + s.ζ / 1800
def duration (k : ℕ) := 1000*k
def limit (k : ℕ) : ℝ := 3^(20*k)
def opening (k : ℕ) : ℕ := 100 * 3^(20*k)
def top (k : ℕ) : ℝ := (k * (2:ℝ)^k)^2
def expense (s : Supply) := overhead (L s) (M s)

def cut (s : Supply) : ℝ :=
  4000 + 60/s.ζ + 3000 * expense s + 2000 * (480000/s.ζ)^20

lemma z1 (s : Supply) : s.ζ ≤ 1 := by
  have he := s.tiny
  unfold A at he
  linarith

lemma base_bounds (s : Supply) : 2 < base s ∧ base s ≤ 3 := by
  unfold base
  constructor <;> linarith [s.hz, z1 s]

lemma ratio_bounds (s : Supply) : 4 < ratio s ∧ ratio s < base s ^ 2 := by
  unfold base ratio
  constructor <;> nlinarith [s.hz]

lemma exp_nn (s : Supply) : 0 ≤ expense s := by
  unfold expense overhead
  linarith [L1 s, sq_nonneg (4+M s)]

variable {k : ℕ} {s : Supply}

lemma cut_parts (hk : cut s ≤ k) :
    4000 ≤ (k:ℝ) ∧ 60/s.ζ ≤ k ∧ 3000 * expense s ≤ k ∧ 2000 * (480000/s.ζ)^20 ≤ k := by
  have h1 := div_nonneg (by norm_num : (0:ℝ) ≤ 60) s.hz.le
  have h2 := exp_nn s
  have h3 : 0 ≤ (480000/s.ζ)^20 := by positivity
  unfold cut at hk
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

lemma grow (hk : cut s ≤ k) :
    2000 * (k:ℝ)^18 ≤ (1+s.ζ/12000)^k := by
  have hz := s.hz
  have h4 := (cut_parts hk).1
  have hk1 : 1 ≤ (k:ℝ) := by linarith
  have hk0 : 0 < (k:ℝ) := by linarith
  have hb : (k:ℝ) ≤ 40 * ((k / 20 : ℕ) : ℝ) := by
    have hh : 4000 ≤ k := by exact_mod_cast h4
    exact_mod_cast (show k ≤ 40 * (k / 20) by omega)
  have he : (k:ℝ) / (480000/s.ζ) ≤ (1+s.ζ/12000)^(k/20) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ s.ζ/12000) (k/20))
    rw [div_div_eq_mul_div]
    linarith [mul_le_mul_of_nonneg_right hb hz.le]
  have hsub := (cut_parts hk).2.2.2
  calc
    _ ≤ 2000 * (k:ℝ)^19 := by gcongr; norm_num
    _ ≤ ((k:ℝ) / (480000/s.ζ))^20 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ (k:ℝ)^19)]
    _ ≤ ((1+s.ζ/12000)^(k/20))^20 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (Nat.div_mul_le_self k 20)

lemma initial_estimate (hk : cut s ≤ k) {n : ℕ} (hn : (n:ℝ) ≤ base s ^ k) :
    (n:ℝ) * (5 + 2 * log (limit k)) ≤ weight s.ζ ^ k := by
  have hb := base_bounds s
  have hz := s.hz
  have hk1 : 1 ≤ (k:ℝ) := by linarith [(cut_parts hk).1]
  have hx : base s * (1+s.ζ/12000) ≤ weight s.ζ := by
    unfold weight
    have hm := mul_le_mul_of_nonneg_right hb.2 hz.le
    unfold base at *
    linarith
  have hl : 5 + 2 * log (limit k) ≤ 2000 * (k:ℝ)^18 := by
    unfold limit
    rw [log_pow]
    push_cast
    have hu : (k:ℝ) ≤ (k:ℝ)^18 := le_self_pow₀ hk1 (by decide)
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
      (Nat.cast_nonneg (α := ℝ) k)]
  calc
    _ ≤ base s^k * (1+s.ζ/12000)^k :=
      mul_le_mul_of_nonneg_left (hl.trans (grow hk)) (Nat.cast_nonneg n) |>.trans
        (mul_le_mul_of_nonneg_right hn (by positivity))
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hx _

lemma large_volume (hk : cut s ≤ k) :
    60/s.ζ + 3 * duration k ≤ ((k^2:ℕ):ℝ) := by
  have ha := cut_parts hk
  unfold duration
  push_cast
  nlinarith [ha.1, ha.2.1]

lemma opening_eq (k : ℕ) : (opening k : ℝ) = 100 * limit k := by
  simp [opening, limit]

lemma one_limit (k : ℕ) : 1 ≤ limit k := one_le_pow₀ (by norm_num)

lemma opening_min (k : ℕ) : 2 ≤ opening k := by
  have h : (2:ℝ) ≤ opening k := by linarith [opening_eq k, one_limit k]
  exact_mod_cast h

lemma ample (hk : 1 ≤ k) :
    200000*(opening k:ℝ)^7 ≤ exp (3*duration k) := by
  have hh : (opening k:ℝ) ≤ 2^7 * 2^(2*(20*k)) := by
    rw [opening_eq, limit, pow_mul 2 2]
    gcongr <;> norm_num
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (opening k)) hh 7
  calc
    _ ≤ (2:ℝ)^18 * (2^7 * 2^(2*(20*k)))^7 := by gcongr; norm_num
    _ ≤ 2^(3*duration k) := by
      rw [← pow_add, ← pow_mul, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold duration
      omega
    _ ≤ _ := by simpa using exp_two (3*duration k)

end LongTails.Proofs.SignedRates
