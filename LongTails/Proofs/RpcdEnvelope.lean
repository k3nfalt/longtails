import LongTails.Proofs.RpcdTransfer
import LongTails.Proofs.RpcdExecution

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

def supported (S : Finset (Fin n)) (x : Point n) : Prop := ∀ i, i ∉ S → x i = 0

def restrictSolve (A : Hessian n) (t : ℝ) (S : Finset (Fin n)) : Point n →ₗ[ℝ] Point n where
  toFun x i := if i ∈ S then A.mulVec x i + t * x i else x i
  map_add' x y := by
    ext i
    by_cases h : i ∈ S <;> simp [h, mulVec_add]
    ring
  map_smul' c x := by
    ext i
    by_cases h : i ∈ S <;> simp [h, mulVec_smul]
    ring

lemma supported_dot {S : Finset (Fin n)} {x : Point n} (hx : supported S x) (y : Point n) :
    x ⬝ᵥ y = ∑ i ∈ S, x i * y i := by
  symm
  exact sum_subset (subset_univ S) fun i _ hi => by rw [hx i hi, zero_mul]

lemma Model.auxiliary (h : Model A s) (x : Point n) (S : Finset (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : Point n, supported S d ∧
      ∀ i ∈ S, A.mulVec x i = A.mulVec d i + t * d i := by
  let L := restrictSolve A t S
  have he (d : Point n) (i : Fin n) :
      L d i = if i ∈ S then A.mulVec d i + t * d i else d i := rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have hh (i : Fin n) := congrFun hd i
    have hz : supported S d := fun i hi => by simpa [he,hi] using hh i
    have hw : quad A d + t * squaredDistance d = 0 := by
      rw [quad, square_dot, supported_dot hz, supported_dot hz, mul_sum, ← sum_add_distrib]
      apply sum_eq_zero
      intro i hi
      have hh' : A.mulVec d i + t * d i = 0 := by simpa [he, hi] using hh i
      linear_combination d i * hh'
    have hq : squaredDistance d ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ h.pos
      linarith [h.energy d, mul_nonneg ht (sq_pos d)]
    ext i
    have hm : d i ^ 2 ≤ squaredDistance d :=
      single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    simp only [Pi.zero_apply]
    nlinarith
  obtain ⟨d,hd⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    (fun i => if i ∈ S then A.mulVec x i else 0)
  refine ⟨d,fun i hi => ?_,fun i hi => ?_⟩
  · simpa [he,hi] using congrFun hd i
  · simpa [he,hi] using (congrFun hd i).symm

def prize (A : Hessian n) (t : ℝ) (x d : Point n) :=
  2 * (d ⬝ᵥ A.mulVec x) - quad A d - t * squaredDistance d

lemma Model.max_prize (h : Model A s) {t : ℝ} (ht : 0 ≤ t)
    {x d y : Point n} {S : Finset (Fin n)} (hd : supported S d)
    (he : ∀ i ∈ S, A.mulVec x i = A.mulVec d i + t * d i) (hy : supported S y) :
    prize A t x y ≤ prize A t x d := by
  have ha (z : Point n) (hz : supported S z) :
      z ⬝ᵥ A.mulVec x = z ⬝ᵥ A.mulVec d + t * (z ⬝ᵥ d) := by
    rw [supported_dot hz, supported_dot hz, supported_dot hz, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [he i hi]
    ring
  have hn := (mul_nonneg h.pos.le (sq_pos (d-y))).trans (h.energy (d-y))
  rw [quad_sub h.symm] at hn
  have hm := mul_nonneg ht (sq_pos (d-y))
  rw [square_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm d y] at hm
  rw [prize, prize, ha y hy, ha d hd, square_dot, square_dot]
  unfold quad at *
  linarith only [hn,hm]

lemma Model.prize_step (h : Model A s) (x d : Point n) (i : Fin n)
    (t : ℝ) (he : A.mulVec x i = A.mulVec d i + t * d i) :
    2 * (quad A x - quad A (move A i x)) +
      prize A t (move A i x) (d - pulse i (d i)) =
      prize A t x d + (1+t)*(2*d i*A.mulVec x i - d i ^ 2) := by
  have hh : squaredDistance (d - pulse i (d i)) = squaredDistance d - d i ^ 2 := by
    rw [square_dot, square_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp [pulse, single_dotProduct, dotProduct_single]
    ring
  rw [h.drop, prize, prize, hh, quad_step h.symm, h.diag, move, mulVec_sub,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, swap_dot h.symm d (pulse i _)]
  unfold pulse
  rw [single_dotProduct, single_dotProduct, single_dotProduct]
  simp only [Matrix.mulVec, dotProduct_single, h.diag, one_mul] at *
  simp only [he]
  ring

lemma Model.prize_bonus (h : Model A s) {t : ℝ} (ht : 1/2 ≤ s+t)
    {x d : Point n} {S : Finset (Fin n)} (hd : supported S d)
    (he : ∀ i ∈ S, A.mulVec x i = A.mulVec d i + t * d i) :
    0 ≤ ∑ i ∈ S, (2*d i*A.mulVec x i - d i ^ 2) := by
  have hh : 2*quad A d + (2*t-1)*squaredDistance d =
      ∑ i ∈ S, (2*d i*A.mulVec x i - d i ^ 2) := by
    rw [quad, square_dot, supported_dot hd, supported_dot hd, mul_sum, mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [he i hi]
    ring
  rw [← hh]
  linarith [h.energy d, mul_le_mul_of_nonneg_right ht (sq_pos d)]

lemma sweep_append (A : Hessian n) (x : Point n) (l r : List (Fin n)) :
    sweep A x (l ++ r) = sweep A (sweep A x r) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, sweep, ih]

lemma av_reverse (S : Finset (Fin n)) (f : List (Fin n) → ℝ) :
    av S (fun l => f l.reverse) = av S f := by
  have hr (l : List (Fin n)) (hl : l ∈ words S) : l.reverse ∈ words S := by
    simpa [words_mem] using hl
  exact expect_bij' (fun l _ => l.reverse) (fun l _ => l.reverse) hr hr
    (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _) (fun _ _ => rfl)

def saving (A : Hessian n) (x : Point n) (S : Finset (Fin n)) :=
  av S (fun l => 2 * (quad A x - quad A (sweep A x l.reverse)))

lemma Model.moreau (h : Model A s) {t : ℝ} (ht : 0 ≤ t) (ht' : 1/2 ≤ s+t)
    (S : Finset (Fin n)) (x y : Point n) (hy : supported S y) :
    prize A t x y ≤ saving A x S := by
  induction S using Finset.strongInductionOn generalizing x y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · have he : y = 0 := funext fun i => hy i (by simp [hS])
      simp [he, hS, prize, saving, quad_zero, squaredDistance, av, words_empty, sweep]
    obtain ⟨d,hd,he⟩ := h.auxiliary x S ht
    let r (i : Fin n) := 2*d i*A.mulVec x i - d i ^ 2
    have hr : 0 ≤ 𝔼 i ∈ S, r i := by
      rw [expect_eq_sum_div_card]
      exact div_nonneg (h.prize_bonus ht' hd he) (by positivity)
    apply (h.max_prize ht hd he hy).trans
    apply (le_add_of_nonneg_right (a := prize A t x d)
      (mul_nonneg (show 0 ≤ 1+t by positivity) hr)).trans
    rw [mul_expect, ← expect_const hS (prize A t x d), ← expect_add_distrib, saving, av_next hS]
    apply expect_le_expect
    intro i hi
    have hu : supported (S.erase i) (d - pulse i (d i)) := by
      intro j hj
      by_cases hw : j = i
      · simp [hw, pulse]
      · simp [pulse, Pi.single_eq_of_ne hw, hd j (fun hm => hj (mem_erase.mpr ⟨hw,hm⟩))]
    unfold r
    rw [← h.prize_step x d i t (he i hi)]
    apply (add_le_add_right (ih _ (erase_ssubset hi) (move A i x) _ hu) _).trans
    unfold saving av
    rw [← expect_const (words_nonempty (S.erase i)) (2*(quad A x - quad A (move A i x))),
      ← expect_add_distrib]
    apply expect_le_expect
    intro l _
    rw [List.reverse_cons, sweep_append, sweep, sweep]
    linarith

lemma Model.envelope (h : Model A s) (x : Point n) :
    epoch A (quad A) x ≤ (1 - min s (1/2)) * quad A x := by
  let c := min s (1/2)
  let t := 1/2 - c
  have hc : 0 < c := lt_min h.pos (by norm_num)
  have hc' : c ≤ 1/2 := min_le_right _ _
  have hs : c ≤ s := min_le_left _ _
  have ht : 0 ≤ t := sub_nonneg.mpr hc'
  have he := h.moreau ht (by unfold t; linarith) univ x ((2*c) • x)
    (fun _ hi => False.elim (hi (mem_univ _)))
  have hh : saving A x univ = 2 * (quad A x - epoch A (quad A) x) := by
    unfold saving
    rw [av_reverse univ (fun l => 2 * (quad A x - quad A (sweep A x l)))]
    simp only [epoch, av, ← mul_expect, expect_sub_distrib, expect_const (words_nonempty _)]
  rw [hh] at he
  have hw : prize A t x ((2*c) • x) =
      4*c*quad A x - 4*c^2*quad A x - 4*c^2*t*squaredDistance x := by
    simp only [prize, quad, square_dot, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [hw] at he
  have hd : c*squaredDistance x ≤ quad A x :=
    (mul_le_mul_of_nonneg_right hs (sq_pos _)).trans (h.energy x)
  change _ ≤ (1-c) * quad A x
  have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*c*t by positivity)
  unfold t at *
  linarith only [he,hu]

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma Model.entry (h : Model A s) {i j : Fin n} (hne : j ≠ i) :
    A i j ^ 2 ≤ (1-s)^2 := by
  have he := h.row_bound (pulse j 1) i
  rw [pulse_quad, h.gram_diag, gram_apply] at he
  simpa [pulse, Matrix.mulVec, dotProduct_single, Pi.single_eq_of_ne (Ne.symm hne), sq] using he

lemma Model.move_size (h : Model A s) (x : Point n) (i : Fin n) :
    move A i x i ^ 2 ≤ ((n:ℝ)-1) * (1-s)^2 * (∑ j ∈ univ.erase i, x j ^ 2) := by
  let S := (univ : Finset (Fin n)).erase i
  have hc : (S.card : ℝ) = n - (1:ℝ) := by
    have hh : S.card + 1 = n := by
      simpa [S] using card_erase_add_one (mem_univ i)
    exact eq_sub_of_add_eq (by exact_mod_cast hh)
  have he : move A i x i = -∑ j ∈ S, A i j * x j := by
    rw [move_at, Matrix.mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i), h.diag]
    unfold S
    ring
  rw [he, neg_sq]
  apply (sum_mul_sq_le_sq_mul_sq S (A i) x).trans
  apply mul_le_mul _ le_rfl (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [← hc]
    positivity
  · have hh := sum_le_sum (s := S) (fun j hj => h.entry (i := i) (j := j) (mem_erase.mp hj).1)
    simpa only [sum_const, nsmul_eq_mul, hc] using hh

lemma touched (A : Hessian n) (x : Point n) {l : List (Fin n)} {i : Fin n}
    (hl : l.Nodup) (hi : i ∈ l) : ∃ y : Point n, sweep A x l i = move A i y i ∧
      ∀ j, y j = x j ∨ y j = sweep A x l j := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    by_cases h : i = k
    · subst k
      refine ⟨sweep A x l, rfl, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        exact Or.inl (sweep_away A (List.nodup_cons.mp hl).1 x)
      · exact Or.inr (move_away A hj _).symm
    · obtain ⟨y,hy,hw⟩ := ih (List.nodup_cons.mp hl).2 ((List.mem_cons.mp hi).resolve_left h)
      refine ⟨y, (move_away A h _).trans hy, fun j => ?_⟩
      rcases hw j with e|e
      · exact Or.inl e
      · by_cases hj : j = k
        · subst j
          exact Or.inl (e.trans (sweep_away A (List.nodup_cons.mp hl).1 x))
        · exact Or.inr (e.trans (move_away A hj _).symm)

lemma Model.near (h : Model A s) [NeZero n] (x : Point n) {l : List (Fin n)}
    (hl : l ∈ words univ) :
    squaredDistance (sweep A x l) ≤ (((n:ℝ)-1)*(1-s))^2 *
      (squaredDistance x + squaredDistance (sweep A x l)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  let D := squaredDistance x + squaredDistance (sweep A x l)
  let z := sweep A x l
  let w := ((n:ℝ)-1)*(1-s)^2
  have hb (i : Fin n) : sweep A x l i ^ 2 ≤ w*D - (w*x i^2 + w*z i^2) := by
    obtain ⟨y,he,hy⟩ := touched A x (words_mem.mp hl).1 (((words_mem.mp hl).2 i).mpr (mem_univ _))
    rw [he, ← mul_add, ← mul_sub]
    apply (h.move_size y i).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg _))
    have hd : D - (x i ^ 2 + z i ^ 2) = ∑ j ∈ univ.erase i, (x j ^ 2 + z j ^ 2) := by
      change (∑ j, x j ^ 2) + (∑ j, z j ^ 2) - _ = _
      rw [← sum_add_distrib, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
    rw [hd]
    apply sum_le_sum
    intro j _
    rcases hy j with hj|hj
    · rw [hj]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hj]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have he := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    sum_add_distrib, ← mul_sum, ← mul_sum] at he
  change squaredDistance z ≤ _ * D
  change squaredDistance z ≤ (n:ℝ) * (w * D) -
    (w*squaredDistance x + w*squaredDistance z) at he
  unfold w D z at he
  unfold D z
  linarith only [he]

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma Model.base_bound (h : Model A s) (k : ℕ) (x : Point n) :
    repeats A k squaredDistance x ≤
      (1-min s (1/2))^k * ((s+n*(1-s))/s) * squaredDistance x := by
  have hp := h.pos
  have hh : 0 ≤ 1 - min s (1/2) := by linarith [min_le_right s (1/2)]
  have he : ∀ z, squaredDistance z ≤ s⁻¹ * quad A z := fun z =>
    (le_inv_mul_iff₀ hp).mpr (h.energy z)
  have hc := (repeats_mono he A k x)
  rw [repeats_mul] at hc
  refine hc.trans ?_
  have hw := (propagate hh h.envelope k x).trans
    (mul_le_mul_of_nonneg_left (h.cap x) (pow_nonneg hh k))
  exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hp.le)).trans_eq (by ring)

lemma Model.near_bound (h : Model A s) [NeZero n] {d : ℝ}
    (hd : d = ((n:ℝ)-1)*(1-s)) (hu : d^2 ≤ 1/4) (k : ℕ) (x : Point n) :
    repeats A k squaredDistance x ≤ (d^2/(1-d^2))^k * squaredDistance x := by
  have hp : 0 < 1-d^2 := by linarith
  apply propagate (by positivity)
  intro z
  apply le_trans _ (expect_const (words_nonempty (univ : Finset (Fin n))) _).le
  apply expect_le_expect
  intro l hl
  have he := h.near z hl
  rw [← hd] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

lemma accuracy_power {q c ε : ℝ} (hq : 0 < q) (hl : q < 1) (hc : 0 < c) (he : 0 < ε) :
    q ^ ⌈log (c/ε) / (-log q)⌉₊ * c ≤ ε := by
  let k := ⌈log (c/ε) / (-log q)⌉₊
  have hh : log (c/ε) ≤ (k:ℝ) * (-log q) :=
    (div_le_iff₀ (neg_pos.mpr (log_neg hq hl))).mp (Nat.le_ceil _)
  rw [log_div hc.ne' he.ne'] at hh
  apply (log_le_log_iff (by positivity) he).mp
  rw [log_mul (by positivity) hc.ne', log_pow]
  change (k:ℝ)*log q + log c ≤ _
  linarith

lemma hit {q c ε X Y : ℝ} (hq : 0 < q) (hl : q < 1) (hc : 0 < c) (he : 0 < ε)
    (hx : 0 ≤ X) (hy : Y ≤ q ^ ⌈log (c/ε) / (-log q)⌉₊ * c * X) :
    Y ≤ ε * X :=
  hy.trans (mul_le_mul_of_nonneg_right (accuracy_power hq hl hc he) hx)

end LongTails.Proofs.Rpcd

end
