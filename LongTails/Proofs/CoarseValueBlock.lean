import LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.CoarseValueBlock

variable {X : Type} {F U : X → ℝ} {x y : X} {t b : ℕ}

inductive Path (F U : X → ℝ) (x : X) : X → ℕ → ℕ → Prop
  | start : Path F U x x 0 0
  | step {y z : X} {t b c : ℕ} (prev : Path F U x y t b)
      (slope : |U z - U y| ≤ 1) (loss : F z ≤ F y + U y + 1)
      (gain : c = 0 → F z ≤ F y - 1 / 8 - U y / 4) : Path F U x z (t + 1) (b + c)

lemma split_path (h : Path F U x y t b) (i j : ℕ) (ht : t = i + j) :
    ∃ z a c, Path F U x z i a ∧ Path F U z y j c ∧ b = a + c := by
  induction h generalizing j with
  | start =>
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact ⟨_, _, _, .start, .start, rfl⟩
  | @step y z t b c prev slope loss gain ih =>
    cases j with
    | zero =>
      have hi : i = t + 1 := by omega
      subst i
      exact ⟨_, _, _, .step prev slope loss gain, .start, rfl⟩
    | succ j =>
      obtain ⟨z, a, c, hz, hy, he⟩ := ih j (by omega)
      exact ⟨z, a, _, hz, .step hy slope loss gain, by omega⟩

lemma window (h : Path F U x y t b) (hu : ∀ z, 0 ≤ U z)
    (n : ℕ) (ht : t ≤ n) {a : ℝ} (ha : a = max 0 (U x - n)) :
    |U y - U x| ≤ t ∧
    F y ≤ F x - t * (1 / 8 + a / 4) + b * (2 * a + 2 * n + 2) := by
  have ha0 : 0 ≤ a := by rw [ha]; exact le_max_left _ _
  have hax : U x - n ≤ a := by rw [ha]; exact le_max_right _ _
  induction h with
  | start => simp
  | @step y z t b c prev slope loss gain ih =>
    obtain ⟨hy, hf⟩ := ih (by omega)
    have htn : (t : ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
    rw [abs_le] at hy slope
    have hay : a ≤ U y := by rw [ha]; exact max_le (hu _) (by linarith)
    push_cast
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    by_cases hc : c = 0
    · rw [hc, Nat.cast_zero]
      linarith [gain hc]
    · have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
      nlinarith [mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 2 * a + 2 * n + 2 by positivity)]

lemma grouped (h : Path F U x y t b) (hu : ∀ z, 0 ≤ U z)
    (n j : ℕ) (ht : t = j * n) (hb : 8 * b ≤ n) :
    F y ≤ F x - t / 8 + b * (2 * n + 2) := by
  induction j generalizing y t b with
  | zero =>
    rw [zero_mul] at ht
    subst t
    cases h
    simp
  | succ j ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨z, a, c, hz, hy, he⟩ := split_path h _ _ ht
    have hf := ih hz rfl (by omega)
    have hw := (window hy hu n le_rfl rfl).2
    have hc : (8 : ℝ) * c ≤ n := by exact_mod_cast (show 8 * c ≤ n by omega)
    rw [ht, he]
    push_cast at hf ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc (le_max_left (0 : ℝ) (U z - n))]

lemma block (h : Path F U x y t b) (hu : ∀ z, 0 ≤ U z)
    (n : ℕ) (ht : t = n * n) (hb : 64 * b ≤ n) :
    F y ≤ F x - t / 16 := by
  have hf := grouped h hu n n ht (by omega)
  have hc : (64 : ℝ) * b ≤ n := by exact_mod_cast hb
  rw [ht] at hf ⊢
  push_cast at hf ⊢
  by_cases hn : n = 0
  · have : b = 0 := by omega
    simpa [hn, this] using hf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg b)]

end LongTails.Proofs.CoarseValueBlock
