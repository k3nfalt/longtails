import LongTails.Proofs.MeanLogisticSecants

open LongTails.Setups.SeparableLogisticLossGDExpectation Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.MeanLogistic

noncomputable section

def bins (d : ℝ) := ⌊2/d⌋₊ + 1

def bin (d x : ℝ) : Fin (bins d) :=
  ⟨min ⌊min 2 x / d⌋₊ ⌊2/d⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma bin_diff {d x y : ℝ} (hd : 0 < d) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : bin d x = bin d y) : min 2 x ≤ min 2 y + d := by
  have e := congrArg Fin.val h
  simp only [bin,min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right
    (min_le_left (2:ℝ) _) hd.le))] at e
  have l := Nat.lt_floor_add_one (min 2 x / d)
  rw [e,div_lt_iff₀ hd] at l
  have u := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity : 0 ≤ min 2 y/d))
  linarith

def weight (q A s : ℝ) := q*A*fade s

lemma control {d q A s t u : ℝ} (hd : 0 < d) (hs : d ≤ 1/4) (qp : 0 < q)
    (ap : 0 < A) (large : 16 ≤ d*(q*A))
    (same : bin d (weight q A s) = bin d (weight q A t))
    (lo : min (fade s) (fade t) ≤ fade u) (hi : fade u ≤ max (fade s) (fade t)) :
    min 2 (weight q A s) ≤ q*slope u*A + 2*d ∧
    (weight q A s ≤ 1 → q*slope u*A ≤ weight q A s + d) := by
  have a : 0 ≤ weight q A s := mul_nonneg (by positivity) (fade_range s).1.le
  have b : 0 ≤ weight q A t := mul_nonneg (by positivity) (fade_range t).1.le
  have l := mul_le_mul_of_nonneg_left lo (mul_pos qp ap).le
  have h := mul_le_mul_of_nonneg_left hi (mul_pos qp ap).le
  rw [mul_min_of_nonneg _ _ (mul_pos qp ap).le] at l
  rw [mul_max_of_nonneg _ _ (mul_pos qp ap).le] at h
  change min (weight q A s) (weight q A t) ≤ _ at l
  change _ ≤ max (weight q A s) (weight q A t) at h
  constructor
  · have e := clipped_slope hd (mul_pos qp ap) large (fade_range u).1.le (fade_range u).2
    change min 2 _ ≤ q*A*slope u + d at e
    have e' := bin_diff hd a b same
    rcases le_total (weight q A s) (weight q A t) with h'|h'
    · rw [min_eq_left h'] at l
      linarith only [min_le_min_left (2:ℝ) l, e, hd]
    rw [min_eq_right h'] at l
    linarith only [min_le_min_left (2:ℝ) l,e,e']
  intro ws
  have r := bin_diff hd b a same.symm
  rw [min_eq_right (by linarith : weight q A s ≤ 2)] at r
  have wt : weight q A t ≤ weight q A s + d :=
    (min_le_iff.mp r).resolve_left (by linarith)
  have e := h.trans (max_le (by linarith) wt)
  linarith only [e,mul_le_mul_of_nonneg_left (slope_range u).2 (mul_pos qp ap).le]

variable {p : Params}

def proxy (x : Rows p) (q : ℝ) (v : Point p) :=
  ∑ i, weight q (‖x i‖^2) ⟪v,x i⟫

abbrev Labels (p : Params) (d : ℝ) := Fin p.n → Bool × Bool × Fin (bins d)

def label (x : Rows p) (q m d : ℝ) (v : Point p) : Labels p d := fun i =>
  (decide (0 ≤ ⟪v,x i⟫), decide (|⟪v,x i⟫| ≤ m), bin d (weight q (‖x i‖^2) ⟪v,x i⟫))

lemma trim {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    min 2 (∑ i, w i) ≤ ∑ i, min 2 (w i) := by
  by_cases all : ∀ i, w i ≤ 2
  · simpa only [min_eq_right (all _)] using (min_le_right (2:ℝ) (∑ i, w i))
  push Not at all
  obtain ⟨i,hi⟩ := all
  apply (min_le_left _ _).trans
  have h := Finset.single_le_sum (f := fun j => min 2 (w j))
    (fun j _ => le_min (by norm_num) (hw j)) (Finset.mem_univ i)
  rwa [min_eq_left hi.le] at h

lemma trace_gap {q m d r : ℝ} {x : Rows p} {v w : Point p}
    (dp : 0 < d) (ds : d ≤ 1/4) (dr : p.n*d = r) (rs : r ≤ 1/64)
    (qp : 0 < q) (xp : ∀ i, 0 < ‖x i‖)
    (large : ∀ i, 16 ≤ d*(q*‖x i‖^2))
    (outside : proxy x q v ≤ 1-4*r ∨ 1+40*r ≤ proxy x q v)
    (eq : label x q m d v = label x q m d w)
    {u : Fin p.n → ℝ} (mid : ∀ i, min ⟪v,x i⟫ ⟪w,x i⟫ ≤ u i ∧ u i ≤ max ⟪v,x i⟫ ⟪w,x i⟫) :
    mass x (fun i => q*slope (u i)) ≤ 1-2*r ∨ 1+32*r ≤ mass x (fun i => q*slope (u i)) := by
  let W := fun i => weight q (‖x i‖^2) ⟪v,x i⟫
  have h (i) := congrFun eq i
  simp only [label,Prod.mk.injEq, decide_eq_decide] at h
  have bounds (i) :=
    control dp ds qp (sq_pos_of_pos (xp i)) (large i) (h i).2.2
      (fade_between (h i).1 (mid i).1 (mid i).2).1
      (fade_between (h i).1 (mid i).1 (mid i).2).2
  have wp (i) : 0 ≤ W i := mul_nonneg (by positivity) (fade_range _).1.le
  have rp : 0 < r := dr ▸ mul_pos (by positivity) dp
  unfold proxy at outside
  unfold mass
  rcases outside with a|a
  · left
    have wl (i) : W i ≤ 1 :=
      (Finset.single_le_sum (f := W) (fun j _ => wp j) (Finset.mem_univ i)).trans
        (a.trans (by linarith))
    have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => (bounds i).2 (wl i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,dr] at H
    linarith
  right
  have H := (trim W wp).trans (Finset.sum_le_sum fun i _ => (bounds i).1)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at H
  unfold W at H
  have b := (le_min (show 1+40*r ≤ 2 by linarith) a).trans H
  linarith

end

end LongTails.Proofs.MeanLogistic
