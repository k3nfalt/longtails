import LongTails.Proofs.SignedScale

noncomputable section

open Real LongTails.Proofs.SignedGrid

namespace LongTails.Proofs.SignedMellin

def weight (ζ : ℝ) := 2 + ζ/1800

lemma rates {ζ : ℝ} (hz : 0 < ζ) (hz1 : ζ ≤ 1) :
    Scaling (3/5) (1/20) ζ (ζ/15) (weight ζ) := by
  have hp : (9:ℝ)/4 ≤ (4:ℝ)^((3:ℝ)/5) := by
    apply le_of_pow_le_pow_left₀ (show (5:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hq : ((4:ℝ)^((3:ℝ)/5))⁻¹ ≤ 4/9 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  unfold weight
  refine ⟨by norm_num, by norm_num, by norm_num, hz, by positivity, by linarith,
    by linarith, by linarith, by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2+ζ/1800)]

lemma entry {t M y : ℝ} (ht : 1 ≤ t) (hM : 1 ≤ M) (hy : 0 ≤ y) (hu : y ≤ M) :
    F t y ≤ t * (4 + 2 * log M) := by
  have ht0 : 0 < t := by linarith
  have hM0 : 0 < M := by linarith
  rcases le_total y t with hs|hs
  · have h1 := (small ht0 hy hs).2
    apply le_of_mul_le_mul_left _ ht0
    linarith [mul_nonneg (sq_nonneg t) (log_nonneg hM), pow_le_pow_left₀ hy hs 2,
      sq_nonneg t]
  · have hj := log_le_log (by linarith : 0 < t+y) (by linarith : t+y ≤ 2*M)
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hM0.ne'] at hj
    have hh : log (t+y) - log t ≤ 1 + log M := by
      linarith [log_nonneg ht, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [(large ht0 hs).2, mul_le_mul_of_nonneg_left hh ht0.le]

lemma entry_list {t M : ℝ} (ht : 1 ≤ t) (hM : 1 ≤ M)
    (h : List ℝ) (hu : ∀ u ∈ h, √u ≤ M) :
    potential t h ≤ h.length * (t * (4 + 2 * log M)) := by
  induction h with
  | nil => simp [potential]
  | cons u us ih =>
    rw [List.forall_mem_cons] at hu
    change F t (√u) + potential t us ≤ _
    rw [List.length_cons]
    push_cast
    linarith [entry ht hM (sqrt_nonneg _) hu.1, ih hu.2]

lemma early {t M ζ : ℝ} (ht : 1 ≤ t) (hM : 1 ≤ M) (_hz : 0 < ζ) (hz1 : ζ ≤ 1)
    (h : List ℝ) (hu : ∀ u ∈ h, √u ≤ M) :
    profile (3/5) (ζ/15) t h ≤ h.length * (5 + 2 * log M) := by
  have ht0 : 0 < t := by linarith
  have h1 : potential t h / t ≤ h.length * (4 + 2 * log M) := by
    rw [div_le_iff₀ ht0]
    exact (entry_list ht hM h hu).trans_eq (by ring)
  have he := load_bounds (3/5) t h
  have h2 := mul_le_mul (show ζ/15 ≤ 1 by linarith) he.2 he.1 zero_le_one
  unfold profile
  linarith

lemma select {t M ζ m : ℝ} {k : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M)
    (hz : 0 < ζ) (hz1 : ζ ≤ 1) (hm : 0 ≤ m) (h : List ℝ)
    (hu : ∀ u ∈ h, √u ≤ M)
    (hs : h.length * (5 + 2 * log M) ≤ weight ζ ^ k)
    (he : ∀ i < k, energy (t * 2^i) h ≤ t * 2^i)
    (hv : (60/ζ + 3*m) * (t * 2^k)^2 ≤ volume ((t * 2^k)^2) h) :
    ∃ i < k, rich (3/5) (1/20) ζ m (t*2^i) h := by
  by_contra! hno
  have s := rates hz hz1
  have ht0 : 0 < t := by linarith
  have hw : 0 < weight ζ := by linarith [s.w2]
  have hi := flow_iter s ht0 h hm k (fun i hi => ⟨he i hi, hno i hi⟩)
  have hp := (div_le_one (pow_pos hw k)).mpr ((early ht hM hz hz1 h hu).trans hs)
  let a := t * 2^k
  have ha : 0 < a := by unfold a; positivity
  have hl : 60/ζ + 3*m ≤ load (3/5) a h := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    exact hv.trans (vol_load s.α0 s.α1 ha h)
  have hj := mul_le_mul_of_nonneg_left hl s.δ0.le
  rw [mul_add, show ζ/15 * (60/ζ) = 4 by field_simp; ring] at hj
  unfold profile at hi hp
  change potential a h / a + ζ/15 * load (3/5) a h ≤ _ at hi
  linarith [div_nonneg (pot_nonneg ha h) ha.le]

end LongTails.Proofs.SignedMellin
