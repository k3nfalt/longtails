import LongTails.Proofs.NestedComponentTree

namespace LongTails.Proofs.NestedComponentTuning

open NestedComponentTree NestedComponentGeometry Real

variable {B r μ ε : ℝ}

noncomputable def depth (B r μ ε : ℝ) :=
  log (1 + log (1 + μ*r^2/ε) / (1 + log (B/r)))

lemma width (hr : 0 < r) (hb : r ≤ B) :
    1 ≤ 1 + log (B/r) := by
  exact le_add_of_nonneg_right (log_nonneg ((one_le_div hr).mpr hb))

lemma depth_nonneg (hr : 0 < r) (hb : r ≤ B) (hm : 0 < μ) (he : 0 < ε) :
    0 ≤ depth B r μ ε := by
  have hw := width hr hb
  exact log_nonneg (le_add_of_nonneg_right (div_nonneg
    (log_nonneg (le_add_of_nonneg_right (by positivity))) (by linarith)))

lemma log_radius (hr : 0 < r) (hb : r ≤ B) (k : ℕ) :
    log r - log (lastRadius B r k) ≤ (2^k - 1) * (48 * (1 + log (B/r))) := by
  have hB := hr.trans_le hb
  have hw := width hr hb
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  induction k with
  | zero => simp [lastRadius]
  | succ k ih =>
    have hp := (radius_le hr hb k).1
    have he : lastRadius B r (k+1) = (lastRadius B r k)^2 / (2^48 * B) :=
      Function.iterate_succ_apply' _ _ _
    rw [he, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hB.ne', Real.log_pow, pow_succ]
    rw [Real.log_div hB.ne' hr.ne'] at ih hw ⊢
    push_cast
    linarith

lemma small_target (hr : 0 < r) (hb : r ≤ B) (hm : 0 < μ) (he : 0 < ε)
    (hd : 1024 ≤ depth B r μ ε) {k : ℕ} (hk : (k : ℝ) ≤ depth B r μ ε / 2) :
    4*ε < μ*(lastRadius B r k)^2 := by
  let L := depth B r μ ε
  let W := 1 + log (B/r)
  let U := log (1 + μ*r^2/ε)
  have hw : 1 ≤ W := width hr hb
  have hw' : 0 < W := by linarith
  have hexp : exp L = 1 + U/W := by
    have hu : 0 ≤ U := log_nonneg (le_add_of_nonneg_right (by positivity))
    exact Real.exp_log (show 0 < 1 + U/W by positivity)
  have hd' : 1024 ≤ L := hd
  have hpow : (2:ℝ)^k ≤ exp (L/2) := by
    refine le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) k) ?_
    rw [← exp_nat_mul, mul_one]
    exact exp_le_exp.mpr hk
  have hu : 256 * (2:ℝ)^k * W ≤ U := by
    have hlarge : 513 ≤ exp (L/2) := by linarith [add_one_le_exp (L/2)]
    have hs : exp L = exp (L/2) * exp (L/2) := by rw [← exp_add]; ring_nf
    have hdiv : 256 * (2:ℝ)^k ≤ U/W := by nlinarith
    exact (le_div_iff₀ hw').mp hdiv
  have hu' : 256 ≤ U := by
    have ha := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
    nlinarith
  have hx : 1 ≤ μ*r^2/ε := by
    have hlog := log_le_sub_one_of_pos (show 0 < 1 + μ*r^2/ε by positivity)
    change 256 ≤ log (1 + μ*r^2/ε) at hu'
    linarith
  have hus : U ≤ 1 + log (μ*r^2/ε) := by
    calc
      _ ≤ log (2 * (μ*r^2/ε)) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity)]
        linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := (radius_le hr hb k).1
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_mul (by norm_num) he.ne',
    log_mul hm.ne' (by positivity), log_pow]
  rw [log_div (by positivity) he.ne', log_mul hm.ne' (by positivity), log_pow] at hus
  have hl := log_radius hr hb k
  change log r - log (lastRadius B r k) ≤ (2^k - 1) * (48 * W) at hl
  push_cast at hus ⊢
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

lemma choose {n t : ℕ} {S L : ℝ} (hn : 0 < n) (_hs : 0 ≤ S)
    (ht : (t : ℝ) ≤ n*(1+S+L) / 2^24) (ht' : ¬(t : ℝ) ≤ n*(1+S) / 2^22)
    (hbig : n < 4*t) :
    1024 ≤ L ∧ ∃ k : ℕ, 5 ≤ k ∧ 32*t ≤ n*k ∧ (k : ℝ) ≤ L/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : (n:ℝ) < 4*t := by exact_mod_cast hbig
  have hl : 1024 ≤ L := by
    apply (mul_le_mul_iff_right₀ hn').mp
    linarith
  let k := ⌊L/2⌋₊
  have hle : (k:ℝ) ≤ L/2 := Nat.floor_le (by linarith)
  have hlt : L/2 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hl,k,?_,?_,hle⟩
  · exact_mod_cast (show (5:ℝ) ≤ k by linarith)
  · have hm := mul_lt_mul_of_pos_left hlt hn'
    exact_mod_cast (show 32*(t:ℝ) ≤ n*k by linarith)

end LongTails.Proofs.NestedComponentTuning
