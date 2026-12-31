import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

namespace LongTails.Proofs.PowerMarginCollisions

variable {ι : Type*} [Fintype ι]

noncomputable def mass (w : ι → ℝ) (g : ι → ℤ) (j : ℤ) : ℝ :=
  ∑ i, if g i = j then w i else 0

noncomputable def pairs (w : ι → ℝ) (g : ι → ℤ) (k : ℤ) : ℝ :=
  ∑ i, ∑ j, if g j = g i + k then w i * w j else 0

lemma pairs_eq (w : ι → ℝ) (g : ι → ℤ) (k : ℤ) :
    pairs w g k = ∑ a ∈ univ.image g, mass w g a * mass w g (a + k) := by
  classical
  have h : ∀ i ∈ univ, g i ∈ univ.image g := fun _ hi => mem_image_of_mem g hi
  unfold pairs
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun a _ => ?_
  unfold mass
  rw [← sum_filter, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [(mem_filter.mp hi).2, mul_sum, mul_ite, mul_zero]

lemma pairs_shift (w : ι → ℝ) (g : ι → ℤ) (k : ℤ) :
    pairs w g k ≤ pairs w g 0 := by
  classical
  let s := univ.image g
  let p := mass w g
  have he : (∑ a ∈ s, p (a + k) ^ 2) ≤ ∑ a ∈ s, p a ^ 2 := by
    have hi : Set.InjOn (fun a : ℤ => a + k) (s : Set ℤ) := fun _ _ _ _ h => add_right_cancel h
    rw [← sum_image (f := fun a => p a ^ 2) hi]
    apply le_trans (b := ∑ a ∈ s ∪ s.image (fun i => i + k), p a ^ 2)
    · exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun i _ _ => sq_nonneg _)
    apply le_of_eq
    symm
    apply sum_subset subset_union_left
    intro a _ ha
    have h : ∀ i, g i ≠ a := by
      intro i hi'
      exact ha (mem_image.mpr ⟨i, mem_univ _, hi'⟩)
    simp [p, mass, h]
  rw [pairs_eq, pairs_eq]
  simp only [add_zero, ← sq]
  have hh : (∑ a ∈ s, p a * p (a + k)) ≤ ∑ a ∈ s, (p a ^ 2 + p (a + k) ^ 2) / 2 := by
    exact sum_le_sum fun a _ => by nlinarith only [sq_nonneg (p a - p (a + k))]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib] at hh
  change (∑ a ∈ s, p a * p (a + k)) ≤ ∑ a ∈ s, p a ^ 2
  linarith only [he, hh]

noncomputable def collision (w f : ι → ℝ) (h : ℝ) : ℝ :=
  ∑ i, ∑ j, if |f j - f i| ≤ h then w i * w j else 0

lemma collision_scale (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    collision w f (n * h) ≤ (2 * (n : ℝ) + 1) * collision w f h := by
  let g (i : ι) := ⌊f i / h⌋
  let s := Icc (-(n : ℤ)) (n : ℤ)
  have he (i j : ι) (hij : f j - f i ≤ n * h) : g j ≤ g i + n := by
    have hl : f j / h ≤ f i / h + ((n : ℤ) : ℝ) := by
      push_cast
      field_simp
      linarith
    simpa [g, Int.floor_add_natCast] using Int.floor_mono hl
  have hu : collision w f (n * h) ≤ ∑ k ∈ s, pairs w g k := by
    unfold collision pairs
    rw [sum_comm (s := s)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := s)]
    refine sum_le_sum fun j _ => ?_
    have hn (k : ℤ) (_ : k ∈ s) : 0 ≤ if g j = g i + k then w i * w j else 0 :=
      by split; exacts [mul_nonneg (hw i) (hw j), le_rfl]
    split
    next hij =>
      obtain ⟨h₁, h₂⟩ := abs_le.mp hij
      have h₃ := he j i (by linarith only [h₁])
      have h₄ := he i j h₂
      have hmem : g j - g i ∈ s := mem_Icc.mpr ⟨by omega, by omega⟩
      simpa only [add_sub_cancel, ite_true] using single_le_sum hn hmem
    next => exact sum_nonneg hn
  have hl : pairs w g 0 ≤ collision w f h := by
    unfold pairs collision
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    next hij =>
      rw [add_zero] at hij
      have heq : (⌊f j / h⌋ : ℝ) = ⌊f i / h⌋ := congrArg Int.cast hij
      have ha : |f j / h - f i / h| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [heq, Int.floor_le (f i / h), Int.floor_le (f j / h),
          Int.lt_floor_add_one (f i / h), Int.lt_floor_add_one (f j / h)]
      rw [← sub_div, abs_div, abs_of_pos hh, div_le_one hh] at ha
      rw [ite_eq_left ha]
    next => split; exacts [mul_nonneg (hw i) (hw j), le_rfl]
  have hc : (s.card : ℝ) = 2 * (n : ℝ) + 1 := by
    have hsc : s.card = 2 * n + 1 := by unfold s; rw [Int.card_Icc]; omega
    rw [hsc]
    push_cast
    ring
  apply hu.trans
  simpa only [nsmul_eq_mul, hc] using
    sum_le_card_nsmul s (pairs w g) (collision w f h) (fun k _ => (pairs_shift w g k).trans hl)

noncomputable def vote (a b : ℝ) : ℝ := if a < b then -1 else if b < a then 1 else 0

lemma vote_mono (b : ℝ) : Monotone fun a => vote a b := by
  intro a a' ha
  simp only [vote]
  split_ifs <;> linarith

lemma vote_increment {h a b a' : ℝ} (ha : a + h < a') (hab : a ≤ b) (hb : b - a ≤ h) :
    1 ≤ vote a' b - vote a b := by
  unfold vote
  split_ifs <;> linarith

lemma collision_charge (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {h : ℝ} (hh : 0 ≤ h)
    (hg : ∀ i, f i + h < g i) :
    collision w f h ≤
      2 * ∑ i, ∑ j, w i * w j * (vote (g i) (f j) - vote (f i) (f j)) := by
  let c (i j : ι) := w i * w j * (vote (g i) (f j) - vote (f i) (f j))
  have hn (i j : ι) : 0 ≤ c i j :=
    mul_nonneg (mul_nonneg (hw i) (hw j))
      (sub_nonneg.mpr (vote_mono (f j) (show f i ≤ g i by linarith only [hg i, hh])))
  have hl (i j : ι) (hle : f i ≤ f j) (hu : f j - f i ≤ h) : w i * w j ≤ c i j :=
    le_mul_of_one_le_right (mul_nonneg (hw i) (hw j)) (vote_increment (hg i) hle hu)
  calc
    collision w f h ≤ ∑ i, ∑ j, (c i j + c j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      next hij =>
        rcases le_total (f i) (f j) with he | he
        · exact (hl i j he (abs_le.mp hij).2).trans (le_add_of_nonneg_right (hn j i))
        · rw [mul_comm]
          exact (hl j i he (by linarith only [(abs_le.mp hij).1])).trans
            (le_add_of_nonneg_left (hn i j))
      next => exact add_nonneg (hn i j) (hn j i)
    _ = _ := by
      simp only [sum_add_distrib, two_mul]
      congr 1
      exact sum_comm

lemma shifted_test (w u : ι → ℝ) (T : Equiv.Perm ι) :
    ∑ i, w i * (u (T i) - u i) = ∑ i, (w (T.symm i) - w i) * u i := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  simpa using (Equiv.sum_comp T (fun i => w (T.symm i) * u i))

lemma walk_increment (w u : ι → ℝ) (T : Equiv.Perm ι) (m : ℕ)
    {D : ℝ} (b : ι → ℝ) (hb : ∀ i, 0 ≤ u (T i) - u i + b i)
    (hc : ∀ k < m, ∀ i, w i ≤ D * w ((T : ι → ι)^[k] i))
    (hw : ∀ i, 0 ≤ w i) (hb' : ∀ i, 0 ≤ b i) :
    ∑ i, w i * (u ((T : ι → ι)^[m] i) - u i) ≤
      m * D * ((∑ i, (w (T.symm i) - w i) * u i) + ∑ i, w i * b i) := by
  let v (i : ι) := u (T i) - u i + b i
  have he (i : ι) : u ((T : ι → ι)^[m] i) - u i ≤
      ∑ k ∈ range m, v ((T : ι → ι)^[k] i) := by
    calc
      _ = ∑ k ∈ range m, (u ((T : ι → ι)^[k+1] i) - u ((T : ι → ι)^[k] i)) :=
        (sum_range_sub (fun k => u ((T : ι → ι)^[k] i)) m).symm
      _ ≤ _ := by
        refine sum_le_sum fun k _ => ?_
        rw [Function.iterate_succ_apply']
        exact le_add_of_nonneg_right (hb' _)
  have hs (k : ℕ) (hk : k ∈ range m) :
      ∑ i, w i * v ((T : ι → ι)^[k] i) ≤ D * ∑ i, w i * v i := by
    calc
      _ ≤ ∑ i, D * (w ((T : ι → ι)^[k] i) * v ((T : ι → ι)^[k] i)) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc k (mem_range.mp hk) i) (hb _)
      _ = _ := by
        rw [← mul_sum]
        exact congrArg (D * ·) (Fintype.sum_bijective _ (T.bijective.iterate k) _
          (fun i => w i * v i) (fun _ => rfl))
  calc
    _ ≤ ∑ i, w i * ∑ k ∈ range m, v ((T : ι → ι)^[k] i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hw i)
    _ = ∑ k ∈ range m, ∑ i, w i * v ((T : ι → ι)^[k] i) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _k ∈ range m, D * ∑ i, w i * v i := sum_le_sum hs
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← shifted_test]
      simp only [v, mul_add, sum_add_distrib]

noncomputable def rank (w f : ι → ℝ) (a : ℝ) := ∑ j, w j * vote a (f j)

lemma rank_bound (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (a : ℝ) :
    |rank w f a| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hw₁.le)
  intro j _
  rw [abs_mul, abs_of_nonneg (hw j)]
  exact mul_le_of_le_one_right (hw j) (by unfold vote; split_ifs <;> norm_num)

lemma rank_mono (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : Monotone (rank w f) := by
  intro a b hab
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (vote_mono (f j) hab) (hw j)

lemma rank_shift (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {h : ℝ} (hh : 0 < h) (T : Equiv.Perm ι) (m : ℕ) {D : ℝ}
    (hc : ∀ k < m, ∀ i, w i ≤ D * w ((T : ι → ι)^[k] i))
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, f i ≤ f (T i) ∨ 2 ≤ b i)
    (hl : ∀ i, f i + h < f ((T : ι → ι)^[m] i) ∨ 2 ≤ b i) :
    collision w f h ≤
      2 * (m * D * ((∑ i, (w (T.symm i) - w i) * rank w f (f i)) + ∑ i, w i * b i)
        + ∑ i, w i * b i) := by
  let u (i : ι) := rank w f (f i)
  let g (i : ι) := max (f ((T : ι → ι)^[m] i)) (f i + 2 * h)
  have hwk : ∀ i, 0 ≤ u (T i) - u i + b i := by
    intro i
    rcases hs i with h₁ | h₂
    · exact add_nonneg (sub_nonneg.mpr (rank_mono w f hw h₁)) (hb i)
    · unfold u
      linarith only [h₂, (abs_le.mp (rank_bound w f hw hw₁ (f (T i)))).1,
        (abs_le.mp (rank_bound w f hw hw₁ (f i))).2]
  let a (i : ι) := if f i + h < f ((T : ι → ι)^[m] i) then f ((T : ι → ι)^[m] i) else g i
  have ha : ∀ i, f i + h < a i := by
    intro i
    unfold a
    split
    next hj => exact hj
    next => exact lt_of_lt_of_le (by linarith : f i + h < f i + 2 * h) (le_max_right _ _)
  have hu (i : ι) : rank w f (a i) ≤ u ((T : ι → ι)^[m] i) + b i := by
    by_cases h₁ : f i + h < f ((T : ι → ι)^[m] i)
    · rw [show a i = f ((T : ι → ι)^[m] i) from ite_eq_left h₁]
      exact le_add_of_nonneg_right (hb i)
    · unfold u
      linarith only [(hl i).resolve_left h₁, (abs_le.mp (rank_bound w f hw hw₁ (a i))).2,
        (abs_le.mp (rank_bound w f hw hw₁ (f ((T : ι → ι)^[m] i)))).1]
  refine (collision_charge w f a hw hh.le ha).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (add_le_add_left (walk_increment w u T m b hwk hc hw hb) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : ∑ j, w i * w j * (vote (a i) (f j) - vote (f i) (f j)) =
      w i * (rank w f (a i) - u i) := by
    simp only [rank, u, mul_sub, sum_sub_distrib, mul_sum, mul_assoc]
  rw [he, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by change _ - u i ≤ _; linarith only [hu i]) (hw i)

lemma noisy_charge (w f c : ι → ℝ) (u : ι → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {h δ B : ℝ} (hc : ∀ i, |c i| ≤ B)
    (hB : 0 ≤ B) (hu : ∀ i j, |u i j - vote (f i) (f j)| ≤
      (if |f j - f i| ≤ h then 2 else 0) + δ) :
    |(∑ i, w i * c i * ∑ j, w j * u i j) - ∑ i, w i * c i * rank w f (f i)| ≤
      B * (2 * collision w f h + δ) := by
  let p (i j : ι) := if |f j - f i| ≤ h then w i * w j else 0
  have he : B * (2 * collision w f h + δ) =
      ∑ i, ∑ j, B * (2 * p i j + w i * w j * δ) := by
    have hd : (∑ i, ∑ j, w i * w j * δ) = δ := by
      simp only [← sum_mul, ← mul_sum, hw₁, one_mul]
    simp only [← mul_sum, sum_add_distrib, hd]
    rfl
  rw [he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  unfold rank
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw i), abs_of_nonneg (hw j)]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (hc i) (hw i))
    (mul_le_mul_of_nonneg_left (hu i j) (hw j)) (mul_nonneg (hw j) (abs_nonneg _))
    (mul_nonneg (hw i) hB)).trans_eq ?_
  unfold p
  split <;> ring

lemma density_error (w f c : ι → ℝ) (T : Equiv.Perm ι)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {e : ℝ} (he : ∑ i, |w (T.symm i) - w i - w i * c i| ≤ e) :
    |(∑ i, (w (T.symm i) - w i) * rank w f (f i)) - ∑ i, w i * c i * rank w f (f i)| ≤ e := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans he)
  intro i _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (rank_bound w f hw hw₁ _)

lemma collision_nonneg (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ℝ) : 0 ≤ collision w f h :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split
    · exact mul_nonneg (hw i) (hw j)
    · exact le_rfl

lemma scaled_floor (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (hl : 1/2 ≤ collision w f (n*h)) :
    1/(6*(n:ℝ)) ≤ collision w f h := by
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith : 0 < 6*(n:ℝ))]
  nlinarith only [hl, collision_scale w f hw hh n,
    mul_le_mul_of_nonneg_right ha (collision_nonneg w f hw h)]

lemma rank_drift (w f c : ι → ℝ) (u : ι → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {h : ℝ} (hh : 0 < h) (T : Equiv.Perm ι) {m : ℕ} (hm : 1 ≤ m)
    (hr : ∀ k < m, ∀ i, w i ≤ 2 * w ((T : ι → ι)^[k] i))
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, f i ≤ f (T i) ∨ 2 ≤ b i)
    (hl : ∀ i, f i + h < f ((T : ι → ι)^[m] i) ∨ 2 ≤ b i)
    {δ : ℝ} (hd : δ ≤ collision w f h)
    (hb₁ : m * (∑ i, w i * b i) ≤ δ / 128)
    (he : m * (∑ i, |w (T.symm i) - w i - w i * (c i / m)|) ≤ δ / 128)
    (hc : ∀ i, |c i| ≤ 1/32)
    (hu : ∀ i j, |u i j - vote (f i) (f j)| ≤
      (if |f j - f i| ≤ h then 2 else 0) + δ) :
    collision w f h / 10 ≤ ∑ i, w i * c i * ∑ j, w j * u i j := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  have h₁ := rank_shift w f hw ht hh T m hr b hb hs hl
  have h₂ := density_error w f (fun i => c i / m) T hw ht (le_refl _)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hm₀.le
  have hs₁ : (m:ℝ) * (∑ i, w i * (c i / m) * rank w f (f i)) =
      ∑ i, w i * c i * rank w f (f i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by field_simp
  rw [mul_sub, hs₁] at h₃
  have hb₂ := mul_le_mul_of_nonneg_right hm' (sum_nonneg (s := univ) (fun i _ =>
    mul_nonneg (hw i) (hb i)))
  have h₄ := (abs_le.mp (noisy_charge w f c u hw ht hc (by norm_num) hu)).1
  linarith only [h₁,h₃,h₄,he,hb₁,hb₂,hd,collision_nonneg w f hw h]

end LongTails.Proofs.PowerMarginCollisions
