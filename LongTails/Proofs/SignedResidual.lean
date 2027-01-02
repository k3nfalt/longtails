import LongTails.Proofs.SignedGrid
import LongTails.Proofs.SignedCredit

noncomputable section

open Finset Polynomial
open LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedGrid

def residual (x : ℝ) (h : List ℝ) : ℝ := (h.map fun t => 1 - t*x).prod

def poly (a : ℝ) : List ℝ → ℂ[X]
  | [] => 1
  | t :: ts => (1 - C ↑(t*a) * X) * poly a ts

lemma deg (a : ℝ) (h : List ℝ) : (poly a h).natDegree ≤ h.length := by
  induction h with
  | nil => simp [poly]
  | cons t ts ih =>
    rw [poly, List.length_cons]
    refine natDegree_mul_le.trans ?_
    have h1 : (1 - C (↑(t*a) : ℂ) * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
    omega

lemma real_nodes (a : ℝ) (h : List ℝ) (j : ℕ) :
    (poly a h).eval (square j) = ↑(residual (a*j^2) h) := by
  induction h with
  | nil => simp [poly, residual]
  | cons t ts ih =>
    rw [poly, eval_mul, ih]
    simp [residual, square, mul_assoc]

lemma at_zero (a : ℝ) (h : List ℝ) : (poly a h).eval 0 = 1 := by
  induction h with
  | nil => simp [poly]
  | cons t ts ih => simp [poly, ih]

lemma imaginary (a : ℝ) (h : List ℝ) :
    1 ≤ ‖(poly a h).eval Complex.I‖ ∧
    ∀ t ∈ h, |t*a| ≤ ‖(poly a h).eval Complex.I‖ := by
  induction h with
  | nil => simp [poly]
  | cons t ts ih =>
    rw [poly, eval_mul, norm_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have ha : 1 ≤ ‖1 - ↑(t*a) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm (1 - ↑(t*a) * Complex.I)
    have hb : |t*a| ≤ ‖1 - ↑(t*a) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm (1 - ↑(t*a) * Complex.I)
    have hc := le_mul_of_one_le_left (norm_nonneg ((poly a ts).eval Complex.I)) ha
    refine ⟨ih.1.trans hc, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hb.trans (le_mul_of_one_le_right (norm_nonneg _) ih.1)
    · exact (ih.2 s hs).trans hc

lemma variation_bound {m : ℕ} (a b : ℝ) (ha : 0 < a) (h : List ℝ) (hd : h.length < m)
    (hb : ∀ j ∈ nodes m, |residual (a*j^2) h| ≤ b) :
    variation h ≤ h.length * (m * (b * (2 * (m + (1 : ℝ)))) / a) := by
  have he := disk ((deg a h).trans_lt hd)
    (b := b) (fun j hj => by simpa [real_nodes] using hb j hj)
    Complex.I (by simp)
  have ht (t : ℝ) (hh : t ∈ h) : |t| ≤ m * (b * (2 * (m + (1 : ℝ)))) / a := by
    rw [le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul]
    exact ((imaginary a h).2 t hh).trans he
  clear he hb hd
  induction h with
  | nil => simp [variation]
  | cons t ts ih =>
    rw [show variation (t :: ts) = |t| + variation ts from rfl, List.length_cons]
    push_cast
    linarith [ht t (by simp), ih (fun s hs => ht s (List.mem_cons_of_mem _ hs))]

def volume (U : ℝ) (h : List ℝ) : ℝ := (h.map fun t => min (max t 0) U).sum

lemma vol_nn {U : ℝ} (hu : 0 ≤ U) (h : List ℝ) : 0 ≤ volume U h :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact le_min (le_max_right _ _) hu

def big (U : ℝ) (h : List ℝ) := h.filter fun t => decide (U ≤ t)

lemma big_le {U : ℝ} (hu : 0 ≤ U) (h : List ℝ) :
    (big U h).length * U ≤ volume U h := by
  induction h with
  | nil => simp [volume, big]
  | cons t ts ih =>
    change _ ≤ min (max t 0) U + volume U ts
    by_cases h : U ≤ t
    · rw [min_eq_right (h.trans (le_max_left _ _))]
      simp only [big, List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul] at *
      linarith
    · simpa [big, h] using ih.trans (le_add_of_nonneg_left (le_min (le_max_right t 0) hu))

lemma discard {U x : ℝ} (hu : 0 ≤ U) (hx : 0 ≤ x) (h : List ℝ) (hw : volume U h * x ≤ 1) :
    (1 - volume U h * x) * |residual x (big U h)| ≤ |residual x h| := by
  induction h with
  | nil => simp [big, residual, volume]
  | cons t ts ih =>
    let u := min (max t 0) U
    have hu0 : 0 ≤ u := le_min (le_max_right _ _) hu
    change (u + volume U ts) * x ≤ 1 at hw
    have h0 := mul_nonneg hu0 hx
    have hv := mul_nonneg (vol_nn hu ts) hx
    specialize ih (by linarith)
    rw [show residual x (t::ts) = (1 - t*x) * residual x ts from rfl, abs_mul]
    change (1 - (u + volume U ts) * x) * _ ≤ _
    by_cases ht : U ≤ t
    · rw [show big U (t::ts) = t :: big U ts by simp [big, ht],
        show residual x (t :: big U ts) = (1-t*x) * residual x (big U ts) from rfl,
        abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by linarith)
        (abs_nonneg _)).trans ih) (abs_nonneg _)
    · have htu : t ≤ u := le_min (le_max_left _ _) (le_of_not_ge ht)
      rw [show big U (t::ts) = big U ts by simp [big, ht]]
      have ht1 : 1 - u*x ≤ |1 - t*x| :=
        le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right htu hx) _) (le_abs_self _)
      refine le_trans ?_ (mul_le_mul ht1 ih
        (mul_nonneg (by linarith) (abs_nonneg _)) (abs_nonneg _))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg h0 hv]) (abs_nonneg _)

lemma volume_bound {m : ℕ} (a b U : ℝ) (ha : 0 ≤ a) (hu : 0 < U)
    (h : List ℝ) (hs : m * U * (a*m^2) ≤ 1/2)
    (hb : ∀ j ∈ nodes m, |residual (a*j^2) h| ≤ b)
    (ht : m * ((2*b) * (2 * (m + (1 : ℝ)))) < 1) : m * U ≤ volume U h := by
  by_contra! hV
  have hd : (big U h).length < m := by
    have hw := (big_le hu.le h).trans_lt hV
    exact_mod_cast (lt_of_mul_lt_mul_right hw hu.le)
  have he := disk ((deg a (big U h)).trans_lt hd) (b := 2*b) (by
    intro j hj
    rw [real_nodes, Complex.norm_real, Real.norm_eq_abs]
    have hx : 0 ≤ a * (j:ℝ)^2 := by positivity
    have hf : volume U h * (a*j^2) ≤ 1/2 := by
      refine le_trans ?_ hs
      have hh := (mem.mp hj).2
      gcongr
    have hi := discard hu.le hx h (by linarith)
    linarith [hb j hj, mul_nonneg (sub_nonneg.mpr hf)
      (abs_nonneg (residual (a*j^2) (big U h)))]) 0 (by simp)
  rw [at_zero, norm_one] at he
  exact ht.not_ge he

end LongTails.Proofs.SignedGrid
