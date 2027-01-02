import LongTails.Proofs.MeanLogisticPullback

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

def move (I : Instance p) (q : ℝ) := step I.val (p.n*q)

def once (I : Instance p) (T : ℕ) (q : ℝ) : ℕ → Set (Point p)
  | 0 => ∅
  | j+1 => {v ∈ space p T q | near I v} ∪
      {v ∈ space p T q | move I q v ∈ once I T q j}

def twice (I : Instance p) (T : ℕ) (q : ℝ) : ℕ → Set (Point p)
  | 0 => ∅
  | j+1 => {v ∈ space p T q | near I v ∧ move I q v ∈ once I T q j} ∪
      {v ∈ space p T q | move I q v ∈ twice I T q j}

lemma once_finite (I : Instance p) (T : ℕ) (q : ℝ) (j : ℕ) : vol p (once I T q j) ≠ ∞ := by
  apply measure_ne_top_of_subset _ (finite_space p T q)
  cases j with
  | zero => exact Set.empty_subset _
  | succ j => exact Set.union_subset (Set.sep_subset _ _) (Set.sep_subset _ _)

lemma twice_finite (I : Instance p) (T : ℕ) (q : ℝ) (j : ℕ) : vol p (twice I T q j) ≠ ∞ := by
  apply measure_ne_top_of_subset _ (finite_space p T q)
  cases j with
  | zero => exact Set.empty_subset _
  | succ j => exact Set.union_subset (Set.sep_subset _ _) (Set.sep_subset _ _)

lemma once_bound (hp : spec.valid p) (I : Instance p) (fit : ready p m 1 0) (T j : ℕ) :
    let q := (m:ℝ)^8
    (vol p).real (once I T q j) ≤ single p j * unitCost p T q := by
  intro q
  induction j with
  | zero => simp [once,single]
  | succ j ih =>
    rw [once,single]
    apply (measureReal_union_le _ _).trans
    have h := near_cost hp I (show 0 < m from fit.1) T
    have a := pull hp I (show 0 < 1 by decide) le_rfl fit
      (Set.sep_subset (space p T q) (fun v => move I q v ∈ once I T q j))
      (once_finite I T q j) (fun _ hv => hv.2) (fun _ _ => Or.inl rfl)
    have f := factor_pos hp (show 0 < 1 by decide)
    simp only [Nat.cast_one,div_one,zero_mul,add_zero] at a
    apply (add_le_add h a).trans
    change _ + (_ + factor p 1 * (vol p).real (once I T q j)) ≤ _
    dsimp only [q] at ih ⊢
    linarith only [mul_le_mul_of_nonneg_left ih f.le]

lemma ready_zero {J : ℝ} (h : ready p m K J) : ready p m K 0 :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(by simpa using (sq_nonneg J).trans h.2.2.2.2)⟩

lemma recurse {τ : ℝ} (hp : spec.valid p) (j : ℕ) (ht : 0 < τ) :
    let K := parts p τ
    let J := gain p j τ
    0 ≤ J ∧ 2*(errors p/K) ≤ τ/2 ∧
    factor p K/(1+J*(p.γ/2)^2) * single p j ≤ τ/4 := by
  intro K J
  have kp : 0 < K := Nat.succ_pos _
  have f := factor_pos hp kp
  have g := (geom hp).1
  have u := single_nonneg hp j
  have jp : 0 ≤ J := div_nonneg (mul_nonneg (by positivity : 0 ≤ 4*factor p K) u)
    (by positivity)
  refine ⟨jp,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have l : 4*errors p/τ ≤ (K:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    rw [div_le_iff₀ ht] at l
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have e : J * (τ * (p.γ/2)^2) = 4 * factor p K * single p j :=
    div_mul_cancel₀ _ (by positivity)
  linarith

lemma twice_bound (hp : spec.valid p) (I : Instance p) (fit : ready p m 1 0)
    (T j : ℕ) {τ : ℝ} (ht : 0 < τ) (sch : schedule p m j τ) :
    let q := (m:ℝ)^8
    (vol p).real (twice I T q j) ≤ τ * unitCost p T q := by
  intro q
  have mp : 0 < m := fit.1
  have qp : 0 < q := by unfold q; positivity
  have up := unit_nonneg p T qp
  induction j generalizing τ with
  | zero => rw [twice,measureReal_empty]; positivity
  | succ j ih =>
    rw [schedule] at sch
    let K := parts p τ
    let J := gain p j τ
    have kp : 0 < K := Nat.succ_pos _
    have f := factor_pos hp kp
    have r : ready p m K J := sch.1
    have sub := ih (τ := τ / (4 * factor p K)) (by positivity) sch.2
    obtain ⟨jp,e,c⟩ := recurse hp j ht
    have a := pull hp I kp jp r
      (Set.sep_subset (space p T q) (fun v => near I v ∧ move I q v ∈ once I T q j))
      (once_finite I T q j) (fun _ hv => hv.2.2) (fun _ hv => Or.inr hv.2.1)
    have b := pull hp I kp le_rfl (ready_zero r)
      (Set.sep_subset (space p T q) (fun v => move I q v ∈ twice I T q j))
      (twice_finite I T q j) (fun _ hv => hv.2) (fun _ _ => Or.inl rfl)
    simp only [zero_mul,add_zero,div_one] at b
    rw [twice]
    apply (measureReal_union_le _ _).trans
    apply (add_le_add a b).trans
    let D := factor p K / (1 + J * (p.γ/2)^2)
    have dp : 0 ≤ D := by unfold D; positivity
    have h1 : D * (vol p).real (once I T q j) ≤ τ/4 * unitCost p T q := by
      apply (mul_le_mul_of_nonneg_left (once_bound hp I fit T j) dp).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right c up
    have h2 : factor p K * (vol p).real (twice I T q j) ≤ τ/4 * unitCost p T q := by
      apply (mul_le_mul_of_nonneg_left sub f.le).trans_eq
      field_simp
    change errors p/K * unitCost p T q + D * (vol p).real (once I T q j) +
      (errors p/K * unitCost p T q + factor p K * (vol p).real (twice I T q j)) ≤ _
    linarith only [h1,h2,mul_le_mul_of_nonneg_right e up]

end

end LongTails.Proofs.MeanLogistic
