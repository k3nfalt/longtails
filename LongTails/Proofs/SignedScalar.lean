import LongTails.Proofs.SignedRates

noncomputable section

open Real LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedMenu LongTails.Proofs.SignedMellin

namespace LongTails.Proofs.SignedRates

variable {k n : ℕ} {s : Supply}

lemma kpos (hk : cut s ≤ k) : 1 ≤ k := by
  exact_mod_cast (show (1:ℝ) ≤ k by linarith [(cut_parts hk).1])

lemma base_pow (hn : (n:ℝ) ≤ base s^k) : (n:ℝ) ≤ 3^k := by
  have hh := base_bounds s
  exact hn.trans (pow_le_pow_left₀ (by linarith) hh.2 _)

lemma coarse_limit (hk : 1 ≤ k) (hn : (n:ℝ) ≤ base s^k) :
    2 * ((n+1:ℕ):ℝ)^5 * (((n+1:ℕ):ℝ) + 1) ≤ limit k := by
  have hp : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have he := base_pow hn
  push_cast
  calc
    _ ≤ 2 * (2*(3:ℝ)^k)^5 * (3*(3:ℝ)^k) := by gcongr <;> linarith
    _ = 192 * ((3:ℝ)^k)^6 := by ring
    _ ≤ (3:ℝ)^5 * (3:ℝ)^(k*6) := by rw [pow_mul]; gcongr; norm_num
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega : 5 + k*6 ≤ 20*k)

def width (k i : ℕ) : ℝ := k*2^i

lemma width_ge (hk : 1 ≤ k) (i : ℕ) : 1 ≤ width k i :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (one_le_pow₀ (by norm_num))

lemma width_le (k : ℕ) {i : ℕ} (hi : i ≤ k) : width k i ^ 2 ≤ top k := by
  unfold width top
  gcongr
  norm_num

lemma T_ge (hk : 1 ≤ k) : 1 ≤ top k := one_le_pow₀ (width_ge hk k)

lemma smooth_budget (hk : cut s ≤ k) (i : ℕ) :
    (duration k + (1:ℝ)) * (1/width k i^2 * overhead (L s) (M s)) +
      (1/opening k : ℝ)*33 ≤ 1 := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast kpos hk
  have he : 100 ≤ (opening k:ℝ) := by linarith [opening_eq k, one_limit k]
  have hw : (k:ℝ) ≤ width k i :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hl := (cut_parts hk).2.2.1
  have hn := exp_nn s
  have ht := width_ge (kpos hk) i
  have h1 : (duration k + (1:ℝ)) * (1/width k i^2 * expense s) ≤ 1/2 := by
    have hu : 0 < width k i := by linarith
    unfold duration
    push_cast
    field_simp
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hw 2,
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hp hn, sq_nonneg (k:ℝ)]
  have h2 : (1/opening k : ℝ)*33 ≤ 1/2 := by
    have hh : (0:ℝ) < opening k := by linarith
    field_simp
    linarith
  exact (add_le_add h1 h2).trans_eq (by norm_num)

def price (n k : ℕ) : ℝ :=
  2 * ((n+1:ℕ):ℝ) + 1024 * top k * ((k^2:ℕ):ℝ)^8 + k * (8*top k + 1)

lemma price_bound (hk : cut s ≤ k) (hn : (n:ℝ) ≤ base s^k) : price n k ≤ ratio s^k := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast kpos hk
  have he : (n:ℝ) ≤ 4^k := (base_pow hn).trans (by gcongr; norm_num)
  have h4 : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have ht : top k = (k:ℝ)^2 * 4^k := by
    unfold top
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hz := s.hz
  have hb : (1+s.ζ/12000)*4 ≤ ratio s := by unfold ratio; linarith
  calc
    price n k ≤ 2000 * (k:ℝ)^18 * 4^k := by
      unfold price
      rw [ht]
      push_cast
      have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide : 3 ≤ 18)) (by
        positivity : (0:ℝ) ≤ 4^k)
      have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 18) hp) (by
        positivity : (0:ℝ) ≤ 4^k)
      have h3 := mul_le_mul (le_self_pow₀ hp (by decide : 18 ≠ 0)) h4 zero_le_one
        (by positivity)
      linarith
    _ ≤ (1+s.ζ/12000)^k * 4^k := mul_le_mul_of_nonneg_right (grow hk) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb _

end LongTails.Proofs.SignedRates
