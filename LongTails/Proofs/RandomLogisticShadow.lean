import LongTails.Proofs.RandomLogisticPerceptron

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.RandomLogisticGrid
open LongTails.Proofs.MeanLogistic
open LongTails.Algorithms.JointLogistic (positive)
open MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params} {δ : ℝ} {T : ℕ}

def soft (x : Rows p) (q : ℝ) (w : Point p) :=
  w + ∑ i, Real.sigmoid (-(q * ⟪w, x i⟫)) • x i

lemma scaled (x : Rows p) (q : ℝ) (w : Point p) (k : ℕ) :
    (step x (p.n * q))^[k] (q • w) = q • (soft x q)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
    simp only [step, gradient, real_inner_smul_left, smul_neg, sub_neg_eq_add, smul_smul,
      soft, smul_add, show (p.n:ℝ)*q*(p.n:ℝ)⁻¹ = q by field_simp]

lemma tail {x a : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    Real.sigmoid (-x) ≤ 1/a := by
  rw [Real.sigmoid_def, neg_neg, one_div]
  exact (inv_le_inv₀ (by positivity) ha).mpr (by linarith [Real.add_one_le_exp x])

lemma approx {v w : Point p} {b q : ℝ} (bp : 0 < b) (qp : 0 < q) (I : Instance p)
    (bound : ‖w-v‖*p.R ≤ b) (safe : ∀ i, 2*b ≤ |⟪v, I.val i⟫|) :
    ‖soft I.val q w - hard I.val v‖ ≤ ‖w-v‖ + p.n * (1/(q*b)*p.R) := by
  let f (i : Fin p.n) := Real.sigmoid (-(q*⟪w,I.val i⟫))
  have each (i : Fin p.n) :
      ‖f i • I.val i - (if ⟪v, I.val i⟫ < 0 then I.val i else 0)‖ ≤ 1/(q*b)*p.R := by
    have h := (abs_real_inner_le_norm (w-v) (I.val i)).trans
      ((mul_le_mul_of_nonneg_left (row_bound I i) (norm_nonneg _)).trans bound)
    rw [inner_sub_left, abs_le] at h
    rcases le_or_gt 0 ⟪v,I.val i⟫ with e|e
    · have h' := safe i
      rw [abs_of_nonneg e] at h'
      rw [ite_eq_right e.not_gt, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sigmoid_nonneg _)]
      exact mul_le_mul (tail (mul_pos qp bp) (mul_le_mul_of_nonneg_left (by linarith) qp.le))
        (row_bound I i) (norm_nonneg _) (by positivity)
    · have h' := safe i
      rw [abs_of_neg e] at h'
      have hf : f i - 1 = -Real.sigmoid (q*⟪w,I.val i⟫) := by
        unfold f
        rw [Real.sigmoid_neg]; ring
      rw [ite_eq_left e, show f i • I.val i - I.val i = (f i - 1) • I.val i by rw [sub_smul, one_smul],
        hf, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (Real.sigmoid_nonneg _)]
      have ht := tail (mul_pos qp bp) (mul_le_mul_of_nonneg_left
        (show b ≤ -⟪w,I.val i⟫ by linarith) qp.le)
      rw [mul_neg, neg_neg] at ht
      exact mul_le_mul ht (row_bound I i) (norm_nonneg _) (by positivity)
  unfold hard active soft
  rw [Finset.sum_filter, add_sub_add_comm, ← Finset.sum_sub_distrib]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  simpa [f] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)

lemma shadow (I : Instance p) (w : Point p) (safe : Safe δ I.val T w)
    (gp : 0 < p.γ) (rp : 0 < p.R) (ep : 0 < p.ε) (k : ℕ) (hk : k ≤ T) :
    let q := scale p δ T
    let b := gap p δ T
    ‖(soft I.val q)^[k] w - (hard I.val)^[k] w‖ * p.R ≤ b := by
  intro q b
  have bp : 0 < b := gap_pos gp rp T
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have qp : 0 < q := by unfold q scale; change 0 < (1/p.ε + _ / b)/b; positivity
  let D := (p.n:ℝ)*(1/(q*b)*p.R)
  have ub (j : ℕ) (hj : j ≤ T) : (j:ℝ)*D*p.R ≤ b := by
    have tj : (j:ℝ) ≤ T+1 := by exact_mod_cast Nat.le_succ_of_le hj
    have sq : q*b = 1/p.ε + (p.n:ℝ)*(T+1)*p.R^2/b := div_mul_cancel₀ _ bp.ne'
    have t := (div_le_iff₀ bp).mp (show (p.n:ℝ)*(T+1)*p.R^2/b ≤ q*b by
      rw [sq]; exact le_add_of_nonneg_left (by positivity))
    unfold D
    rw [show (j:ℝ)*(p.n*(1/(q*b)*p.R))*p.R = (p.n:ℝ)*j*p.R^2/(q*b) by ring,
      div_le_iff₀ (by positivity), mul_comm b]
    exact le_trans (by gcongr) t
  suffices h : ‖(soft I.val q)^[k] w - (hard I.val)^[k] w‖ ≤ (k:ℝ)*D from
    (mul_le_mul_of_nonneg_right h rp.le).trans (ub k hk)
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : k ≤ T := by omega
    obtain ⟨c, _, hc⟩ := encoded I.val w k ht
    have e (i) : 2*b ≤ |⟪(hard I.val)^[k] w, I.val i⟫| := by rw [hc]; exact safe i c
    have bd := (mul_le_mul_of_nonneg_right (ih ht) rp.le).trans (ub k ht)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
    exact (approx bp qp I bd e).trans (add_le_add (ih ht) le_rfl)

lemma safe_hit (I : Instance p) (gp : 0 < p.γ) (gr : p.γ ≤ p.R) (ep : 0 < p.ε)
    (s : Grid p δ T) (safe : Safe δ I.val T (start p δ T s))
    (time : 32*(p.R/p.γ)^2*(p.n:ℝ) ≤ T) :
    draw p δ T s ∉ failure I.val T := by
  let q := scale p δ T
  let b := gap p δ T
  let w := start p δ T s
  have rp := gp.trans_le gr
  have bp : 0 < b := gap_pos gp rp T
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have qp : 0 < q := by unfold q scale; change 0 < (1/p.ε + _ / b)/b; positivity
  obtain ⟨k, hk, he⟩ := hard_hit I gp gr w (start_norm s rp) time
  obtain ⟨c, _, hc⟩ := encoded I.val w k hk
  have bd := shadow I w safe gp rp ep k hk
  let v := (hard I.val)^[k] w
  let u := (soft I.val q)^[k] w
  have each (i : Fin p.n) : Real.log (1+Real.exp (-⟪q • u,I.val i⟫)) ≤ p.ε := by
    have e : 2*b ≤ |⟪v, I.val i⟫| := by unfold v; rw [hc]; exact safe i c
    have vs : 0 ≤ ⟪v, I.val i⟫ := le_of_not_gt fun h =>
      (Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) he
    rw [abs_of_nonneg vs] at e
    have h := (abs_real_inner_le_norm (u-v) (I.val i)).trans
      ((mul_le_mul_of_nonneg_left (row_bound I i) (norm_nonneg _)).trans bd)
    rw [inner_sub_left, abs_le] at h
    have sq : q*b = 1/p.ε + (p.n:ℝ)*(T+1)*p.R^2/b := div_mul_cancel₀ _ bp.ne'
    have lo : 1/p.ε ≤ ⟪q • u,I.val i⟫ := by
      rw [real_inner_smul_left]
      apply le_trans _ (mul_le_mul_of_nonneg_left (show b ≤ ⟪u,I.val i⟫ by linarith) qp.le)
      rw [sq]; exact le_add_of_nonneg_right (by positivity)
    have et : Real.exp (-⟪q • u,I.val i⟫) ≤ p.ε := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) ep, ← one_div]
      linarith [Real.add_one_le_exp ⟪q • u,I.val i⟫]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-⟪q • u,I.val i⟫) by positivity)]
  change q • w ∉ miss I.val (positive (p.n*q)).val T
  rw [positive, dite_eq_left (mul_pos np qp), hit_iff]
  refine ⟨k, hk, ?_⟩
  rw [scaled, loss, div_le_iff₀ np, mul_comm]
  simpa [u] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)

lemma grid_upper (I : Instance p) (hp : spec.valid p) (dp : 0 < δ)
    (time : 32*(p.R/p.γ)^2*(p.n:ℝ) ≤ (T:ℝ)) :
    (gridLaw p δ T : Measure _) (failure I.val T) < ENNReal.ofReal δ := by
  have ⟨⟨_, _, ep, _, gp, gr⟩, _⟩ := hp
  change Measure.map (draw p δ T) (PMF.uniformOfFintype (Grid p δ T)).toMeasure
    (failure I.val T) < _
  rw [Measure.map_apply (measurable_of_finite _) (failure_measurable _ _)]
  refine lt_of_le_of_lt (measure_mono ?_) (grid_bound I gp (gp.trans_le gr) dp T)
  intro s h hs
  exact safe_hit I gp gr ep s hs time h

end

end LongTails.Proofs.RandomLogistic
