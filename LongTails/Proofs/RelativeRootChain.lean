import LongTails.Proofs.MintyChainGeometry

open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.RelativeRootChain

open MintyChainGeometry

noncomputable section

variable {n d k : ℕ}

def tail (v : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j, if i ≤ j.val then v j ^ 2 else 0

lemma tail_mono (v : Fin n → ℝ) {i j : ℕ} (h : i ≤ j) : tail v j ≤ tail v i := by
  apply Finset.sum_le_sum
  intro l _
  split_ifs <;> first | exact le_rfl | positivity | omega

lemma tail_step (v : Fin n → ℝ) (i : Fin n) :
    tail v i = v i ^ 2 + tail v (i.val + 1) := by
  unfold tail
  have he : v i ^ 2 = ∑ j, if j = i then v j ^ 2 else 0 := by simp
  rw [he]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | ring1 | omega

def gate (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  max 0 (min 1 (3 - Real.sqrt (tail v i)))

def active (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if tail v i ≤ 9 then v i else 0

lemma active_sum (v : Fin n → ℝ) : ∑ i, active v i ^ 2 ≤ 9 := by
  classical
  by_cases h : ∃ i : Fin n, tail v i ≤ 9
  · let S := Finset.univ.filter (fun i : Fin n => tail v i ≤ 9)
    have hs : S.Nonempty := by simpa [S, Finset.Nonempty] using h
    let i := S.min' hs
    have hi := (Finset.mem_filter.mp (S.min'_mem hs)).2
    refine le_trans ?_ hi
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : tail v j ≤ 9
    · have hij : i ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      simp [active, hj, show i.val ≤ j.val from hij, i]
    · simp only [active, ite_eq_right hj]
      split <;> simp [sq_nonneg]
  · push Not at h
    simp [active, fun i => not_le.mpr (h i)]

lemma gate_bounds (v : Fin n → ℝ) (i : Fin n) : 0 ≤ gate v i ∧ gate v i ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma gate_zero (v : Fin n → ℝ) (i : Fin n) (h : 9 < tail v i) : gate v i = 0 := by
  have hs : 3 ≤ Real.sqrt (tail v i) := Real.le_sqrt_of_sq_le (by linarith)
  exact max_eq_left ((min_le_right ..).trans (by linarith))

def masked (v : Fin n → ℝ) (i : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j => if i ≤ j.val then v j else 0)

lemma masked_norm (v : Fin n → ℝ) (i : ℕ) : ‖masked v i‖ = Real.sqrt (tail v i) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≤ j.val <;> simp [masked, h, Real.norm_eq_abs]

lemma gate_diff (v w : Fin n → ℝ) (i : Fin n) :
    |gate v i - gate w i| ≤ Real.sqrt (∑ j, (v j - w j) ^ 2) := by
  refine (clamp_lipschitz _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← masked_norm, ← masked_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  simp only [masked, PiLp.sub_apply]
  split <;> simp [Real.norm_eq_abs, sq_nonneg]

def pulse (v : Fin n → ℝ) (i : Fin n) : ℝ := gate v i * v i

lemma pulse_bound (v : Fin n → ℝ) : ∑ i, pulse v i ^ 2 ≤ 9 := by
  refine le_trans (Finset.sum_le_sum ?_) (active_sum v)
  intro i _
  unfold pulse active
  split
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(gate_bounds v i).1,
      (gate_bounds v i).2])
  · rename_i h
    simp [gate_zero v i (not_le.mp h)]

lemma pulse_one (v w : Fin n → ℝ) (i : Fin n) (h : gate w i ≤ gate v i) :
    (pulse v i - pulse w i) ^ 2 ≤ 2 * (v i - w i) ^ 2 +
      2 * (∑ j, (v j - w j) ^ 2) * active v i ^ 2 := by
  have he : pulse v i - pulse w i =
      gate w i * (v i - w i) + (gate v i - gate w i) * active v i := by
    unfold pulse active
    split
    · ring
    · rename_i hn
      have hz := gate_zero v i (not_le.mp hn)
      have hw := le_antisymm (h.trans hz.le) (gate_bounds w i).1
      simp [hz, hw]
  have hd := gate_diff v w i
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
  have hs := sq_le_sq₀ (sub_nonneg.mpr h) (Real.sqrt_nonneg _) |>.mpr hd
  rw [Real.sq_sqrt (by positivity)] at hs
  rw [he]
  have aux (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a-b)]
  refine le_trans (aux _ _) ?_
  rw [mul_pow, mul_pow, mul_assoc 2 (∑ j, (v j - w j) ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
    (by nlinarith [(gate_bounds w i).1, (gate_bounds w i).2])) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by norm_num))

lemma pulse_diff (v w : Fin n → ℝ) :
    ∑ i, (pulse v i - pulse w i) ^ 2 ≤ 38 * ∑ i, (v i - w i) ^ 2 := by
  let D := ∑ i, (v i - w i) ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  have h (i : Fin n) : (pulse v i - pulse w i) ^ 2 ≤ 2 * (v i - w i) ^ 2 +
      2 * D * active v i ^ 2 + 2 * D * active w i ^ 2 := by
    rcases le_total (gate w i) (gate v i) with hi|hi
    · exact le_add_of_le_of_nonneg (pulse_one v w i hi) (by positivity)
    · have hw := pulse_one w v i hi
      simp only [sub_sq_comm (w _) (v _), sub_sq_comm (pulse w i) (pulse v i)] at hw
      rw [add_right_comm]
      exact le_add_of_le_of_nonneg hw (by positivity)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  change _ ≤ 38 * D
  change _ ≤ 2 * D + _ + _ at hh
  nlinarith [mul_le_mul_of_nonneg_left (active_sum v) hD,
    mul_le_mul_of_nonneg_left (active_sum w) hD]

def shrink (δ x : ℝ) := clip 1 (x - clip δ x)

lemma shrink_zero {δ x : ℝ} (hx : |x| ≤ δ) : shrink δ x = 0 := by
  rw [abs_le] at hx
  unfold shrink clip
  rw [min_eq_right hx.2, max_eq_right hx.1, sub_self]
  norm_num

lemma shrink_diff (δ x y : ℝ) : |shrink δ x - shrink δ y| ≤ 2 * |x-y| := by
  refine (clip_lipschitz ..).trans ?_
  rw [show x - clip δ x - (y - clip δ y) = x - y - (clip δ x - clip δ y) by ring]
  linarith [abs_sub (x-y) (clip δ x - clip δ y), clip_lipschitz δ x y]

lemma shrink_small {δ x : ℝ} (hd : 0 ≤ δ) (hx : shrink δ x ^ 2 ≤ 1 / 4) :
    x ^ 2 ≤ 2 * shrink δ x ^ 2 + 2 * δ ^ 2 := by
  have hc := clip_abs_le δ x hd
  have he : shrink δ x = x - clip δ x := by
    unfold shrink clip at hx ⊢
    generalize x - max (-δ) (min δ x) = t at hx ⊢
    rcases le_total t (-1) with h|h
    · rw [min_eq_right (by linarith), max_eq_left h] at hx
      norm_num at hx
    · rcases le_total t 1 with g|g
      · rw [min_eq_right g, max_eq_right h]
      · rw [min_eq_left g, max_eq_right (by norm_num)] at hx
        norm_num at hx
  rw [he]
  nlinarith [sq_nonneg (x - 2 * clip δ x), sq_le_sq.mpr (hc.trans (le_abs_self δ))]

def response (v : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cases 1 (fun i => 4 * pulse v i.castSucc)

lemma response_norm (v : Fin (k + 1) → ℝ) : ∑ i, response v i ^ 2 ≤ 145 := by
  have h := pulse_bound v
  rw [Fin.sum_univ_castSucc] at h
  rw [Fin.sum_univ_succ]
  simp only [response, Fin.cases_zero, Fin.cases_succ, mul_pow, ← Finset.mul_sum]
  nlinarith [sq_nonneg (pulse v (Fin.last k))]

lemma response_diff (v w : Fin (k + 1) → ℝ) :
    ∑ i, (response v i - response w i) ^ 2 ≤ 608 * ∑ i, (v i - w i) ^ 2 := by
  have h := pulse_diff v w
  rw [Fin.sum_univ_castSucc] at h
  rw [Fin.sum_univ_succ]
  simp only [response, Fin.cases_zero, Fin.cases_succ, ← mul_sub, mul_pow, ← Finset.mul_sum]
  nlinarith [sq_nonneg (pulse v (Fin.last k) - pulse w (Fin.last k))]

lemma tail_small (v : Fin (k + 1) → ℝ) (i : ℕ) (h : tail v i ≤ 1 / 4)
    (j : Fin (k + 1)) (hj : i ≤ j.val) : v j ^ 2 ≤ 1 / 4 := by
  have ht := (tail_mono v hj).trans h
  rw [tail_step] at ht
  have hp : 0 ≤ tail v (j.val + 1) := by
    unfold tail
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  linarith

lemma suffix_shift (v : Fin (k + 1) → ℝ) (i : ℕ) (ht : tail v i ≤ 4)
    (hl : v (Fin.last k) = 0) :
    tail (response v) (i+1) = 16 * tail v i := by
  unfold tail
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun j : Fin (k+1) =>
    if i ≤ j.val then v j ^ 2 else 0)]
  simp only [Fin.val_zero, show ¬ i + 1 ≤ 0 by omega, ↓reduceIte, zero_add, hl, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, add_zero, Fin.val_succ,
    Nat.succ_le_succ_iff, Fin.val_castSucc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i hj
    have h := (tail_mono v hj).trans ht
    have hg : gate v j.castSucc = 1 := by
      have hs : Real.sqrt (tail v j.val) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      unfold gate
      rw [Fin.val_castSucc, min_eq_left (by linarith), max_eq_right zero_le_one]
    simp only [response, Fin.cases_succ, pulse, hg]
    ring
  · simp

lemma response_gap (x : Fin (k + 1) → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hs : (k + 1 : ℝ) * δ ^ 2 ≤ 1 / 64) (hl : |x (Fin.last k)| ≤ δ) :
    1 / 16 ≤ ∑ j, (x j - response (fun i => shrink δ (x i)) j) ^ 2 := by
  let v := fun i => shrink δ (x i)
  by_contra! h
  change ∑ j, (x j - response v j) ^ 2 < 1 / 16 at h
  have step (i : Fin (k+1)) (hi : tail v (i.val + 1) ≤ 1 / 4) : tail v i ≤ 1 / 4 := by
    have hv : |v i| ≤ 1 := clip_abs_le 1 _ zero_le_one
    have ht : tail v i ≤ 4 := by
      rw [tail_step]
      nlinarith [sq_le_sq.mpr (hv.trans (le_abs_self 1))]
    have hu : tail (response v) (i.val+1) ≤
        2 * (∑ j, (x j - response v j) ^ 2) + 4 * tail v (i.val+1) +
          ∑ _j : Fin (k+1), 4 * δ ^ 2 := by
      unfold tail
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i hj
        have hh : x j ^ 2 ≤ 2 * v j ^ 2 + 2 * δ ^ 2 :=
          shrink_small hd (tail_small v _ hi j hj)
        nlinarith [sq_nonneg (2 * x j - response v j)]
      · positivity
    rw [suffix_shift v _ ht (shrink_zero hl), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hu
    push_cast at hu
    linarith
  have allSmall (i : ℕ) (hi : i ≤ k+1) : tail v i ≤ 1 / 4 := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have hz (j : Fin (k+1)) : ¬ k + 1 ≤ j.val := by omega
      simp [tail, hz]
    | of_succ i hi ih => exact step ⟨i, hi⟩ ih
  have hz := tail_small v 0 (allSmall 0 (by omega)) 0 le_rfl
  have hx : x 0 ^ 2 ≤ 2 * v 0 ^ 2 + 2 * δ ^ 2 := shrink_small hd hz
  have hr := Finset.single_le_sum (f := fun j => (x j - response v j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [show response v 0 = 1 by simp [response]] at hr
  have hd2 : δ ^ 2 ≤ 1 / 64 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]
  nlinarith [sq_nonneg (x 0 - 3/4)]

end

end LongTails.Proofs.RelativeRootChain
