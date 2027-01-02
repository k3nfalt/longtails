import LongTails.Proofs.RpcdExecution

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ}

def draw (A : Hessian n) (f : Point n → ℝ) (x : Point n) :=
  𝔼 i, f (move A i x)

def independent (A : Hessian n) : ℕ → (Point n → ℝ) → Point n → ℝ
  | 0, f => f
  | k+1, f => independent A k (draw A f)

lemma independent_mono {f g : Point n → ℝ} (h : ∀ x, f x ≤ g x)
    (A : Hessian n) (k : ℕ) (x : Point n) :
    independent A k f x ≤ independent A k g x := by
  induction k generalizing f g with
  | zero => exact h x
  | succ k ih =>
    rw [independent, independent]
    exact ih fun _ => expect_le_expect fun _ _ => h _

lemma independent_add (A : Hessian n) (k : ℕ) (f g : Point n → ℝ) (x : Point n) :
    independent A k (fun y => f y + g y) x = independent A k f x + independent A k g x := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have he : draw A (fun y => f y + g y) = fun z => draw A f z + draw A g z := by
      ext
      exact expect_add_distrib _ _ _
    rw [independent, he, ih, independent, independent]

lemma independent_mul (A : Hessian n) (k : ℕ) (c : ℝ) (f : Point n → ℝ) (x : Point n) :
    independent A k (fun y => c * f y) x = c * independent A k f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have he : draw A (fun y => c * f y) = fun z => c * draw A f z := by
      ext
      simp only [draw, ← mul_expect]
    rw [independent, he, ih, independent]

lemma independent_jensen (A : Hessian n) (k : ℕ) (f : Point n → ℝ) (x : Point n) :
    (independent A k f x)^2 ≤ independent A k (fun z => f z ^ 2) x := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    rw [independent, independent]
    apply (ih (draw A f)).trans
    apply independent_mono
    intro z
    let y := fun i => f (move A i z)
    rcases isEmpty_or_nonempty (Fin n) with hn|hn
    · simp [draw]
    let c := 𝔼 i, y i
    have hh : (𝔼 i, (2*c*y i - c^2)) ≤ 𝔼 i, (y i)^2 :=
      by
        apply expect_le_expect
        intro i _
        nlinarith [sq_nonneg (y i-c)]
    rw [expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at hh
    change c^2 ≤ 𝔼 i, (y i)^2
    change 2*c*c-c^2 ≤ _ at hh
    linarith

def flat (n : ℕ) (s : ℝ) : Hessian n :=
  s • (1 : Hessian n) + (1-s) • Matrix.of (fun _ _ => (1:ℝ))

def total (x : Point n) : ℝ := ∑ i, x i

lemma flat_grad (s : ℝ) (x : Point n) (i : Fin n) :
    (flat n s).mulVec x i = s*x i + (1-s)*total x := by
  simp only [flat, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [mulVec, dotProduct, total]

lemma flat_model {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) : Model (flat n s) s := by
  refine ⟨hs,hu,fun _ => by simp [flat], ?_⟩
  have he : (gram (flat n s) s).IsHermitian := by
    ext i j
    simp [gram, flat]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg he
  intro x
  rw [star_trivial]
  have hw : x ⬝ᵥ (gram (flat n s) s).mulVec x = (1-s)*(total x)^2 := by
    simp only [dotProduct, gram_apply, flat_grad, add_sub_cancel_left, ← sum_mul]
    unfold total
    ring
  exact hw.symm ▸ mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)

lemma flat_min (s : ℝ) (hn : 2 ≤ n) :
    ∃ x : Point n, x ≠ 0 ∧ (flat n s).mulVec x = s • x := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let x := pulse i 1 - pulse j 1
  refine ⟨x, ?_, ?_⟩
  · intro he
    have hi : i ≠ j := by simp [i,j]
    simpa [x, pulse, Pi.single_eq_of_ne hi] using congrFun he i
  · have hh : total x = 0 := by simp [x, total, pulse, sum_sub_distrib, Pi.single_apply]
    ext l
    simp [flat_grad,hh]

def skip (n : ℕ) : ℝ := 1 - 1/(n:ℝ)

variable [NeZero n]

lemma draw_total (s : ℝ) (x : Point n) :
    draw (flat n s) total x = s * skip n * total x := by
  have he (i : Fin n) : total (move (flat n s) i x) = total x - (s*x i + (1-s)*total x) := by
    rw [← flat_grad]
    simp [total, move, pulse, sum_sub_distrib, Pi.single_apply]
  simp only [draw, he, expect_eq_sum_div_card, sum_sub_distrib, sum_add_distrib,
    sum_const, ← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold total skip
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp
  ring

omit [NeZero n] in
lemma draw_error (A : Hessian n) (x : Point n) (i : Fin n) :
    squaredDistance (move A i x) = squaredDistance x - x i^2 + move A i x i ^ 2 := by
  rw [squaredDistance, squaredDistance, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase univ (fun j => x j ^ 2) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, move A i x j ^ 2) = ∑ j ∈ univ.erase i, x j ^ 2 :=
    sum_congr rfl fun j hj => by rw [move_away A (mem_erase.mp hj).1]
  rw [he]
  ring

lemma draw_flat (s : ℝ) (x : Point n) :
    skip n * squaredDistance x + ((1-s)*skip n)^2 * total x ^ 2 ≤
      draw (flat n s) squaredDistance x := by
  let y (i : Fin n) := move (flat n s) i x i
  have he (i : Fin n) : y i = (1-s)*(x i - total x) := by
    rw [show y i = _ from move_at _ _ _, flat_grad]
    ring
  have ha : (𝔼 i, y i) = -((1-s)*skip n) * total x := by
    simp only [he, expect_eq_sum_div_card, ← mul_sum, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, skip, total]
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    field_simp
    ring
  have hw : (𝔼 i, (y i)^2) ≥ (𝔼 i, y i)^2 := by
    let c := 𝔼 i, y i
    have hh : (𝔼 i, (2*c*y i - c^2)) ≤ 𝔼 i, (y i)^2 :=
      by
        apply expect_le_expect
        intro i _
        nlinarith [sq_nonneg (y i-c)]
    rw [expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at hh
    unfold c at hh
    linarith
  rw [ha, mul_pow, neg_sq] at hw
  simp only [draw, draw_error, expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty]
  have hh : (𝔼 i, x i^2) = squaredDistance x / n := by
    simp [expect_eq_sum_div_card, squaredDistance]
  rw [hh]
  unfold y at hw
  rw [show skip n * squaredDistance x = squaredDistance x - squaredDistance x / n by
    unfold skip
    ring]
  exact add_le_add le_rfl hw

lemma skip_nonneg (m : ℕ) [NeZero m] : 0 ≤ skip m := by
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  unfold skip
  exact sub_nonneg.mpr (by rw [div_le_iff₀ (by linarith : 0 < (m:ℝ))]; linarith)

lemma independent_total (s : ℝ) (x : Point n) (t : ℕ) :
    independent (flat n s) t total x = (s*skip n)^t * total x := by
  induction t with
  | zero => simp [independent]
  | succ t ih =>
    rw [independent, show draw (flat n s) total = _ from funext (draw_total s (n := n)),
      independent_mul, ih, pow_succ']
    ring

lemma independent_flat (s : ℝ) (t : ℕ) :
    skip n ^ t * (1 + ((n:ℝ)-1)*(1-s)^2 * ∑ j ∈ range t, (s^2*skip n)^j) * n ≤
      independent (flat n s) t squaredDistance (fun _ => 1) := by
  let x : Point n := fun _ => 1
  induction t with
  | zero => simp [independent, squaredDistance]
  | succ t ih =>
    have he := independent_mono (draw_flat s) (flat n s) t x
    rw [independent_add, independent_mul, independent_mul] at he
    have hh := independent_jensen (flat n s) t total x
    rw [independent_total, show total x = (n:ℝ) by simp [total, x]] at hh
    rw [independent]
    refine le_trans ?_ he
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ih (skip_nonneg n))
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _)))
    rw [sum_range_succ, pow_succ (skip n)]
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have hp : skip n * n = (n:ℝ)-1 := by unfold skip; field_simp
    rw [← hp]
    simp only [mul_pow, ← pow_mul, mul_comm t 2]
    exact le_of_eq (by ring)

lemma flat_example (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    let p : Problem := { n := n, σ := s, x0 := fun _ => 1 }
    p.Valid ∧ p.accepts (flat n s) ∧ ∀ t : ℕ,
      skip n ^ t * (1 + ((n:ℝ)-1)*(1-s)^2 * ∑ j ∈ range t, (s^2*skip n)^j) *
        squaredDistance p.x0 ≤ independent (flat n s) t squaredDistance p.x0 := by
  let p : Problem := { n := n, σ := s, x0 := fun _ => 1 }
  have hx : (fun _ : Fin n => (1:ℝ)) ≠ 0 := by
    intro he
    simpa using congrFun he ⟨0,by omega⟩
  have hh := flat_model (n := n) hs hu
  refine ⟨⟨hs,hu,hx⟩,⟨hh.diag,hh.psd,flat_min s hn⟩,fun t => ?_⟩
  simpa [p, squaredDistance] using independent_flat (n := n) s t

lemma Model.draw_drop {A : Hessian n} {s : ℝ} (h : Model A s) (x : Point n) :
    draw A (quad A) x ≤ (1-s/n) * quad A x := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : s * quad A x ≤ squaredDistance (A.mulVec x) := by
    have hh := sq_pos (A.mulVec x - s • x)
    rw [square_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, dotProduct_comm (A.mulVec x) x,
      ← square_dot, ← square_dot, ← quad] at hh
    simp only [smul_eq_mul] at hh
    linarith [mul_le_mul_of_nonneg_left (h.energy x) h.pos.le]
  simp only [draw, h.drop, sum_sub_distrib, sum_const, nsmul_eq_mul,
    expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  unfold squaredDistance at he
  field_simp
  linarith

lemma Model.iid_bound {A : Hessian n} {s : ℝ} (h : Model A s) (x : Point n) (t : ℕ) :
    independent A t squaredDistance x ≤
      (1-s/n)^t * ((s+n*(1-s))/s) * squaredDistance x := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hs := h.pos
  have hq : 0 ≤ 1-s/n := sub_nonneg.mpr (by
    rw [div_le_iff₀ (by linarith : 0 < (n:ℝ))]
    linarith [h.le])
  have he (k : ℕ) : independent A k (quad A) x ≤ (1-s/n)^k * quad A x := by
    induction k with
    | zero => simp [independent]
    | succ k ih =>
      rw [independent, pow_succ', mul_assoc]
      have hh := independent_mono h.draw_drop A k x
      rw [independent_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ih hq)
  have hc := independent_mono h.energy A t x
  rw [independent_mul] at hc
  apply le_of_mul_le_mul_left _ hs
  refine (hc.trans (he t)).trans ((mul_le_mul_of_nonneg_left (h.cap x)
    (pow_nonneg hq t)).trans_eq ?_)
  field_simp

end LongTails.Proofs.Rpcd

end
