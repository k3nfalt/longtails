import LongTails.Proofs.PooledFeedbackBlocks
import LongTails.Proofs.PooledFeedbackRate

open OracleTemplate
open LongTails.Setups.PooledErrorFeedback LongTails.Algorithms.PooledErrorFeedback

namespace LongTails.Proofs.PooledFeedback

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma run_rate [CompleteSpace E] {L R D : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (u : E) (hmin : IsMinOn f Set.univ u) (hu : ‖u‖ ≤ R)
    (r : List E → E) (hr : r [] = 0) (hb : ∀ h, energy r h ≤ (h.length : ℝ) * D ^ 2)
    (N m : ℕ) (hN : 0 < N) (hm : 0 < m) :
    let x := execute (device g r) (method L m) (fun _ => 2*m*N)
    L * (N : ℝ) ^ 2 * (f x - f u) ≤
      16 * ((L * R) ^ 2 + (N : ℝ) ^ 2 * (5 * N * D ^ 2 / (m : ℝ) ^ 2)) := by
  let w : State E × List E := (fresh ⟨0, 0, 0⟩ 0 0, [])
  let W (k : ℕ) := walk L m g r w (2*m*k)
  let e (k : ℕ) := error m r (W k)
  let s (k : ℕ) := (W k).1.s
  have hw (k : ℕ) : W (k+1) = walk L m g r (W k) (2*m) := by
    unfold W walk
    rw [Nat.mul_succ, Nat.add_comm]
    exact Function.iterate_add_apply (step g r (method L m)) _ _ w
  have hready (k : ℕ) : ready (W k) ∧ (W k).2.length = 2*m*k := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [hw]
      obtain ⟨h₁,h₂,_⟩ := block hm L g r (W k) ih.1
      exact ⟨h₁, h₂.trans (by rw [ih.2, Nat.mul_succ])⟩
  have hstep (k : ℕ) : s (k+1) = advance L (s k) (g (center (s k)) + e k - e (k+1)) := by
    unfold s e
    rw [hw]
    exact (block hm L g r (W k) (hready k).1).2.2.1
  have ht (k : ℕ) : 4 * (m : ℝ) ^ 3 * ∑ i ∈ Finset.range k, ‖e (i+1)‖ ^ 2 ≤
      10 * energy r (W k).2 := by
    induction k with
    | zero => rw [show (W 0).2 = [] from rfl]; simp [energy]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have ha := (block hm L g r (W k) (hready k).1).2.2.2
      unfold e
      rw [hw]
      unfold e at ih
      linarith only [ha, ih]
  have herr : ∑ i ∈ Finset.range N, ‖e (i+1)‖ ^ 2 ≤ 5 * N * D ^ 2 / (m : ℝ) ^ 2 := by
    have ha := hb (W N).2
    rw [(hready N).2] at ha
    push_cast at ha
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (m : ℝ) by positivity)
    linarith only [ht N, ha]
  have he : e 0 = 0 := by
    change (2 * (m : ℝ))⁻¹ • ((0 : E) + r [] - 0) = 0
    simp [hr]
  have ha := accelerated_rate hL hc hg hl u hmin hu s e N hN rfl he hstep
  dsimp only
  erw [execute_device g r (method L m) (2*m*N) () (fun _ => ())]
  exact ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left herr (sq_nonneg _)) _) (by norm_num))

lemma tune {L R D ε : ℝ} {N m : ℕ} (hL : 0 < L) (hD : 0 ≤ D) (hε : 0 < ε)
    (hN : 0 < N) (hn : 8 * Real.sqrt (L * R ^ 2 / ε) ≤ N)
    (hm : 16 * D * Real.sqrt (N / (L * ε)) < m) (x : ℝ)
    (h : L * (N : ℝ) ^ 2 * x ≤
      16 * ((L * R) ^ 2 + (N : ℝ) ^ 2 * (5 * N * D ^ 2 / (m : ℝ) ^ 2))) :
    x ≤ ε := by
  have ha := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at ha
  have ha' : 64 * (L * R ^ 2) ≤ (N : ℝ) ^ 2 * ε := by
    rw [← mul_div_assoc] at ha
    linarith only [(div_le_iff₀ hε).mp ha]
  have hb := pow_le_pow_left₀ (by positivity) hm.le 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc] at hb
  have hb' := (div_le_iff₀ (by positivity : 0 < L * ε)).mp hb
  have hmp : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hb'' : 160 * (5 * N * D ^ 2 / (m : ℝ) ^ 2) ≤ 5 * L * ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hb', mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg D)]
  apply le_of_mul_le_mul_left _ (show 0 < L * (N : ℝ) ^ 2 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left ha' hL.le,
    mul_le_mul_of_nonneg_left hb'' (sq_nonneg (N : ℝ)),
    show 0 ≤ L * (N : ℝ) ^ 2 * ε by positivity]

end LongTails.Proofs.PooledFeedback
