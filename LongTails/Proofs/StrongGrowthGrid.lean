import LongTails.Proofs.StationarityPulse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace LongTails.Proofs.StrongGrowthGrid

open LongTails.Proofs.StationarityPulse

def strain (K j : ℕ) : ℝ := Real.log K - Real.log (j + 1)

lemma log_increment (j : ℕ) :
    ((j : ℝ) + 1) * Real.log (j + 1) - j * Real.log j ≤ Real.log (j + 1) + 1 := by
  by_cases hj : j = 0
  · simp [hj]
  have hp : (0 : ℝ) < j := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < ((j : ℝ) + 1) / j by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at h'
  linarith

lemma sum_strain (K : ℕ) : ∑ j ∈ Finset.range K, strain K j ≤ K := by
  let f (j : ℕ) : ℝ := j * Real.log j
  have h (j : ℕ) : strain K j ≤ (Real.log K + 1) - (f (j + 1) - f j) := by
    simp only [strain, f, Nat.cast_add, Nat.cast_one]
    linarith [log_increment j]
  have hs := Finset.sum_le_sum (s := Finset.range K) (fun j _ => h j)
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub f, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  simp only [f, Nat.cast_zero, zero_mul, sub_zero] at hs
  linarith

def tariff (K : ℕ) (D : ℝ) (j : ℕ) : ℝ :=
  D + 2 + 2 * strain K j + if j = 0 then (K : ℝ) else 0

lemma strain_nonneg {K j : ℕ} (hj : j < K) : 0 ≤ strain K j := by
  apply sub_nonneg.mpr
  exact Real.log_le_log (by positivity) (by exact_mod_cast hj)

lemma tariff_nonneg {K j : ℕ} (hj : j < K) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ tariff K D j := by
  have := strain_nonneg hj
  unfold tariff
  split <;> positivity

lemma sum_tariff (K : ℕ) {D : ℝ} (hD : 1 ≤ 2 * D) :
    ∑ j ∈ Finset.range K, tariff K D j ≤ 11 * K * D := by
  simp only [tariff, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_range]
  have h := sum_strain K
  have h' := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  split <;> linarith

def slab (K : ℕ) (z : ℝ) := ⌊K * |z|⌋₊

lemma slab_lt {K : ℕ} (hK : 0 < K) {z : ℝ} (hz : |z| < 1) : slab K z < K := by
  apply Nat.floor_lt (by positivity) |>.mpr
  exact mul_lt_of_lt_one_right (by positivity) hz

lemma slab_close {K : ℕ} {z w : ℝ} (h : slab K z = slab K w) :
    (K : ℝ) * |z| < K * |w| + 1 := by
  have h₁ := Nat.lt_floor_add_one ((K : ℝ) * |z|)
  unfold slab at h
  rw [h] at h₁
  exact h₁.trans_le (add_le_add_left (Nat.floor_le (by positivity)) _)

def offset (M K : ℕ) (i : Fin (M * K)) : ℝ := (i.val : ℝ) / (M * K : ℝ)

def height (M K : ℕ) (x : ℝ) (i : Fin (M * K)) :=
  pulse M (x - offset M K i)

def side (M K : ℕ) (x : ℝ) (i : Fin (M * K)) :=
  Int.fract (x - offset M K i) - 1 / 2

lemma index_unique {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (x : ℝ)
    (i j : Fin (M * K))
    (h : (M : ℝ) * K * |side M K x i - side M K x j| < 1) : i = j := by
  let a (u : Fin (M * K)) : ℤ := u.val + (M : ℤ) * K * ⌊x - offset M K u⌋
  have he : (M : ℝ) * K * (side M K x i - side M K x j) = (a j : ℝ) - a i := by
    simp only [side, Int.fract, a, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    unfold offset
    field_simp
    ring
  rw [← abs_of_pos (show 0 < (M : ℝ) * K by positivity), ← abs_mul, he] at h
  have hij : |a j - a i| < 1 := by exact_mod_cast h
  have ha : a i = a j := by obtain ⟨_, _⟩ := abs_lt.mp hij; omega
  have hmod := congrArg (fun n : ℤ => n % ((M : ℤ) * K)) ha
  have hi : (i.val : ℤ) < (M : ℤ) * K := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (M : ℤ) * K := by exact_mod_cast j.isLt
  simp only [a, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega : 0 ≤ (i.val : ℤ)) hi,
    Int.emod_eq_of_lt (by omega : 0 ≤ (j.val : ℤ)) hj] at hmod
  exact Fin.ext (by exact_mod_cast hmod)

def gap (M K : ℕ) (x : ℝ) (i : Fin (M * K)) := mass M - height M K x i

lemma gap_small {M K : ℕ} (hM : 2 ≤ M) {x : ℝ} {i : Fin (M * K)}
    (hi : height M K x i ≠ 0) : |gap M K x i| < 1 := by
  have hm : 2 ≤ (M : ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M : ℝ) := by linarith
  have ha := mass_lower hm'
  have hb := mass_upper hm'
  have hc : 0 < mass M := lt_of_lt_of_le (by positivity) ha
  have hd : mass M ≤ 1 := hb.trans (one_div_le_one_div_of_le zero_lt_one hm' |>.trans (by norm_num))
  have he : 0 < height M K x i := lt_of_le_of_ne (pulse_nonneg _ _) (Ne.symm hi)
  have hf : height M K x i ≤ 1 := pulse_le hm' _
  unfold gap
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma same_side {x y : ℝ} (h : decide (0 ≤ x) = decide (0 ≤ y)) :
    |x - y| = |(|x| - |y|)| := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := by simpa [hx] using h.symm
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · have hy : ¬ 0 ≤ y := by simpa [hx] using h.symm
    rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy), neg_sub_neg, abs_sub_comm]

def label (M K : ℕ) (x : ℝ) (i : Fin (M * K)) : Bool × Bool × ℕ :=
  (decide (0 ≤ side M K x i), decide (0 ≤ gap M K x i), slab K (gap M K x i))

lemma label_inj {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (x : ℝ)
    {i j : Fin (M * K)} (hi : height M K x i ≠ 0) (hj : height M K x j ≠ 0)
    (h : label M K x i = label M K x j) : i = j := by
  simp only [label, Prod.mk.injEq] at h
  have he (u : Fin (M * K)) (hu : height M K x u ≠ 0) :
      gap M K x u = mass M - (1 - 2 * M * |side M K x u|) := by
    unfold height pulse at hu
    unfold gap height pulse side
    rw [max_eq_right (by by_contra! he; exact hu (max_eq_left he.le))]
  have ha : (K : ℝ) * |gap M K x i - gap M K x j| < 1 := by
    rw [same_side h.2.1, ← abs_of_pos (show (0 : ℝ) < K by positivity), ← abs_mul, mul_sub]
    exact abs_lt.mpr
      ⟨by linarith [slab_close (K := K) (z := gap M K x j) (w := gap M K x i) h.2.2.symm],
        by linarith [slab_close (K := K) (z := gap M K x i) (w := gap M K x j) h.2.2]⟩
  rw [he i hi, he j hj, show mass M - (1 - 2 * M * |side M K x i|) -
    (mass M - (1 - 2 * M * |side M K x j|)) =
    2 * M * (|side M K x i| - |side M K x j|) by ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 * M by positivity)] at ha
  apply index_unique hM hK x
  rw [same_side h.1]
  linarith

def price (M K : ℕ) (D x : ℝ) (i : Fin (M * K)) :=
  if height M K x i = 0 then 0 else tariff K D (slab K (gap M K x i))

lemma price_sum {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {D : ℝ} (hD : 1 ≤ 2 * D) (x : ℝ) :
    ∑ i, price M K D x i ≤ 44 * K * D := by
  classical
  let s := Finset.univ.filter (fun i => height M K x i ≠ 0)
  let t : Finset (Bool × Bool × ℕ) := Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range K)
  let f := fun j : Bool × Bool × ℕ => tariff K D j.2.2
  have hs : Set.InjOn (label M K x) s := by
    intro i hi j hj
    exact label_inj (by omega) hK x (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have ht : s.image (label M K x) ⊆ t := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hh := slab_lt hK (gap_small hM (Finset.mem_filter.mp hi).2)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr hh⟩⟩
  calc
    _ = ∑ i ∈ s, f (label M K x i) := by
      simp only [s, Finset.sum_filter, price, f, label, ite_not]
    _ = ∑ j ∈ s.image (label M K x), f j := (Finset.sum_image hs).symm
    _ ≤ ∑ j ∈ t, f j := Finset.sum_le_sum_of_subset_of_nonneg ht (fun j hj _ =>
      tariff_nonneg (Finset.mem_range.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hj).2).2) (by linarith))
    _ ≤ _ := by
      simp [t, f, Finset.sum_product]
      linarith [sum_tariff K hD]

def chance (b z : ℝ) := 1 / (1 + b * z ^ 2)

lemma chance_bounds {b : ℝ} (hb : 0 < b) (z : ℝ) :
    0 < chance b z ∧ chance b z ≤ 1 := by
  unfold chance
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg z)])⟩

def rate (b : ℝ) := Real.log (1 + 1 / b)

lemma rate_lower {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : 1 ≤ 2 * rate b := by
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at ha
  have h : 2 ≤ 1 + 1 / b := by linarith [(one_le_div hb).mpr hb']
  unfold rate
  linarith [Real.log_le_log (by norm_num) h]

lemma price_pos {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {D : ℝ} (hD : 0 ≤ D)
    (x : ℝ) (i : Fin (M * K)) : 0 ≤ price M K D x i := by
  unfold price
  split
  · exact le_rfl
  · next hi => exact tariff_nonneg (slab_lt hK (gap_small hM hi)) hD

lemma price_active {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K)
    {x : ℝ} {i : Fin (M * K)} (hi : height M K x i ≠ 0) :
    1 ≤ price M K 1 x i := by
  have h := strain_nonneg (slab_lt hK (gap_small hM hi))
  rw [price, ite_eq_right hi, tariff]
  split <;> linarith

lemma mask_bound {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1) (x : ℝ) (i : Fin (M * K)) (hi : height M K x i ≠ 0)
    (hl : price M K (rate b) x i < K) :
    Real.exp (-price M K (rate b) x i) ≤ 1 - chance b (gap M K x i) := by
  let z := gap M K x i
  let j := slab K z
  have hz : |z| < 1 := gap_small hM hi
  have hj : j < K := slab_lt hK hz
  rw [price, ite_eq_right hi, tariff] at hl ⊢
  have hj0 : j ≠ 0 := by
    intro h
    change rate b + 2 + 2 * strain K j + (if j = 0 then (K : ℝ) else 0) < K at hl
    rw [ite_eq_left h] at hl
    linarith [strain_nonneg hj, rate_lower hb hb']
  rw [ite_eq_right hj0, add_zero]
  have hjp : (0 : ℝ) < j := by positivity
  have hu : (j : ℝ) ≤ K * |z| := Nat.floor_le (by positivity)
  have hz' : 0 < |z| := pos_of_mul_pos_right (hjp.trans_le hu) (by positivity : (0 : ℝ) ≤ K)
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hz')
  have h₁ : Real.log (j + 1) ≤ Real.log K + Real.log |z| + 1 := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    have h₂ : (j : ℝ) + 1 ≤ 2 * (K * |z|) := by linarith
    have h₃ := Real.log_le_log (by positivity) h₂
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) hz'.ne'] at h₃
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he : Real.exp (-(rate b + 2 + 2 * strain K j)) ≤
      Real.exp (Real.log (z ^ 2) - rate b) := by
    rw [Real.exp_le_exp, ← sq_abs z, Real.log_pow]
    unfold strain
    norm_num at h₁ ⊢
    linarith
  refine he.trans ?_
  rw [Real.exp_sub, Real.exp_log hz2, rate, Real.exp_log (by positivity)]
  change z ^ 2 / (1 + 1 / b) ≤ 1 - 1 / (1 + b * z ^ 2)
  have hsq : z ^ 2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ b * z ^ 2 by positivity)]

end LongTails.Proofs.StrongGrowthGrid
