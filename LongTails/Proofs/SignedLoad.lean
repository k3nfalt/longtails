import LongTails.Proofs.SignedMellin
import LongTails.Proofs.SignedResidual

noncomputable section

open Real LongTails.Proofs.SignedGrid

namespace LongTails.Proofs.SignedMellin

def unitCost (α t u : ℝ) : ℝ := min ((|u| / t^2) ^ α) 1

def load (α t : ℝ) (h : List ℝ) : ℝ := (h.map (unitCost α t)).sum

def mark (t u : ℝ) : ℝ := if t^2 ≤ |u| then 1 else 0

def count (t : ℝ) (h : List ℝ) : ℝ := (h.map (mark t)).sum

lemma cost_bounds (α t u : ℝ) :
    0 ≤ unitCost α t u ∧ unitCost α t u ≤ 1 :=
  ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

lemma load_bounds (α t : ℝ) (h : List ℝ) : 0 ≤ load α t h ∧ load α t h ≤ h.length := by
  induction h with
  | nil => simp [load]
  | cons u us ih =>
    rw [show load α t (u::us) = unitCost α t u + load α t us from rfl, List.length_cons]
    push_cast
    constructor <;> linarith [(cost_bounds α t u).1, (cost_bounds α t u).2]

lemma mark_cost {α t u : ℝ} (ha : 0 ≤ α) (ht : 0 < t) (hm : t^2 ≤ |u|) :
    unitCost α t u = 1 := by
  exact min_eq_right (one_le_rpow ((one_le_div (by positivity)).mpr hm) ha)

lemma small_cost {α t u : ℝ} (ha : 0 ≤ α) (hm : |u| < t^2) :
    unitCost α t u = (|u| / t^2)^α := by
  have ht := (abs_nonneg u).trans_lt hm
  exact min_eq_left (rpow_le_one (by positivity) ((div_le_one ht).mpr hm.le) ha)

lemma vol_load {α t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : 0 < t) (h : List ℝ) :
    volume (t^2) h ≤ load α t h * t^2 := by
  induction h with
  | nil => simp [volume, load]
  | cons u us ih =>
    change min (max u 0) (t^2) + volume (t^2) us ≤ (unitCost α t u + load α t us) * t^2
    rw [add_mul]
    refine add_le_add ?_ ih
    rcases le_or_gt (t^2) |u| with hm|hm
    · rw [mark_cost ha ht hm, one_mul]
      exact min_le_right _ _
    refine (min_le_left _ _).trans ((max_le (le_abs_self _) (abs_nonneg _)).trans ?_)
    rw [← div_le_iff₀ (by positivity : 0 < t^2), small_cost ha hm]
    nth_rw 1 [← Real.rpow_one (|u| / t^2)]
    exact rpow_le_rpow_of_exponent_ge' (by positivity)
      ((div_le_one (by positivity)).mpr hm.le) ha ha'

lemma decay {α t : ℝ} (ha : 0 ≤ α) (ht : 0 < t) (h : List ℝ) :
    load α (2*t) h ≤ (4^α)⁻¹ * load α t h + count t h := by
  have hi (u : ℝ) : unitCost α (2*t) u ≤ (4^α)⁻¹ * unitCost α t u + mark t u := by
    unfold mark
    split_ifs with hm
    · exact (cost_bounds _ _ _).2.trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (cost_bounds _ _ _).1))
    · rw [add_zero, small_cost ha (lt_of_not_ge hm)]
      refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [show |u| / (2*t)^2 = (|u| / t^2) / 4 by ring,
        Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, mul_comm]
  clear ht
  induction h with
  | nil => simp [load, count]
  | cons u us ih =>
    simp only [load, count, List.map_cons, List.sum_cons] at *
    linarith [hi u]

lemma change_F {α t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : 0 < t) (u : ℝ) :
    2 * F t (√u) ≤ F (2*t) (√u) + 12 * t * unitCost α t u := by
  rcases le_total t (√u) with h|h
  · have hm : t^2 ≤ |u| := by
      have hu := Real.sqrt_pos.mp (ht.trans_le h)
      rw [abs_of_pos hu, ← Real.sq_sqrt hu.le]
      gcongr
    rw [mark_cost ha ht hm, mul_one]
    exact telescope ht h
  have hv := vol_load ha ha' ht [u]
  simp only [volume, load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hv
  have hsq : (√u)^2 ≤ unitCost α t u * t^2 := by
    refine le_trans (le_min ?_ (by gcongr : (√u)^2 ≤ t^2)) hv
    rcases le_total 0 u with hu|hu
    · rw [sq_sqrt hu]; exact le_max_left _ _
    · rw [sqrt_eq_zero_of_nonpos hu, zero_pow (by decide : 2 ≠ 0)]
      exact le_max_right _ _
  have hx := (small ht (sqrt_nonneg _) h).2
  have hg := pos (show 0 < 2*t by positivity) (sqrt_nonneg u)
  have hc := (cost_bounds α t u).1
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_nonneg ht.le hg, mul_nonneg hc (sq_nonneg t)]

end LongTails.Proofs.SignedMellin
