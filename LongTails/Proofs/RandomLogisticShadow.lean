import LongTails.Proofs.RandomLogisticPerceptron
import LongTails.Proofs.MeanLogisticUpper

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.RandomLogisticBall
open LongTails.Proofs.MeanLogistic
open LongTails.Algorithms.JointLogistic (positive zeroStartParams)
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

lemma tail (y : ℝ) : Real.sigmoid (-y) ≤ Real.exp (-y) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos y) (by linarith)

lemma approx {v w : Point p} {b q : ℝ} (qp : 0 < q) (I : Instance p)
    (bound : ‖w-v‖*p.R ≤ b) (safe : ∀ i, 2*b ≤ |⟪v, I.val i⟫|) :
    ‖soft I.val q w - hard I.val v‖ ≤ ‖w-v‖ + p.n * (Real.exp (-(q*b))*p.R) := by
  let f (i : Fin p.n) := Real.sigmoid (-(q*⟪w,I.val i⟫))
  have each (i : Fin p.n) :
      ‖f i • I.val i - (if ⟪v, I.val i⟫ < 0 then I.val i else 0)‖ ≤ Real.exp (-(q*b))*p.R := by
    have h := (abs_real_inner_le_norm (w-v) (I.val i)).trans
      ((mul_le_mul_of_nonneg_left (row_bound I i) (norm_nonneg _)).trans bound)
    rw [inner_sub_left, abs_le] at h
    rcases le_or_gt 0 ⟪v,I.val i⟫ with e|e
    · have h' := safe i
      rw [abs_of_nonneg e] at h'
      rw [ite_eq_right e.not_gt, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sigmoid_nonneg _)]
      have m := mul_le_mul_of_nonneg_left (show b ≤ ⟪w,I.val i⟫ by linarith) qp.le
      exact mul_le_mul ((tail _).trans (Real.exp_le_exp.mpr (by linarith))) (row_bound I i)
        (norm_nonneg _) (by positivity)
    · have h' := safe i
      rw [abs_of_neg e] at h'
      have hf : f i - 1 = -Real.sigmoid (q*⟪w,I.val i⟫) := by
        unfold f
        rw [Real.sigmoid_neg]; ring
      rw [ite_eq_left e, show f i • I.val i - I.val i = (f i - 1) • I.val i by
        rw [sub_smul, one_smul], hf, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (Real.sigmoid_nonneg _)]
      have m := mul_le_mul_of_nonneg_left (show b ≤ -⟪w,I.val i⟫ by linarith) qp.le
      have t := tail (-(q*⟪w,I.val i⟫))
      rw [neg_neg] at t
      exact mul_le_mul (t.trans (Real.exp_le_exp.mpr (by linarith))) (row_bound I i)
        (norm_nonneg _) (by positivity)
  unfold hard active soft
  rw [Finset.sum_filter, add_sub_add_comm, ← Finset.sum_sub_distrib]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  simpa [f] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)

lemma decay (hp : spec.valid p) (dp : 0 < δ) :
    0 < width p δ ∧ 0 < scale p δ ∧ Real.exp (-(scale p δ*width p δ)) ≤ p.ε ∧
      (horizon p:ℝ)*p.n*Real.exp (-(scale p δ*width p δ)) ≤ width p δ := by
  obtain ⟨⟨_, _, ep, el, gp, gr⟩, _⟩ := hp
  have rp := gp.trans_le gr
  have τp : 0 < width p δ := by unfold width; have := p.d.pos; positivity
  set τ := width p δ with hτ
  set M := max (p.n*horizon p/τ) (1/p.ε) with hM
  have e1 : 1 < 1/p.ε := by rw [lt_div_iff₀ ep]; linarith [Real.log_two_lt_d9]
  have Mp : 1 < M := e1.trans_le (le_max_right _ _)
  have sc : scale p δ * τ = Real.log M := by
    change Real.log M / τ * τ = _
    field_simp
  have ex : Real.exp (-(scale p δ*τ)) = M⁻¹ := by
    rw [sc, Real.exp_neg, Real.exp_log (by linarith)]
  have lp := Real.log_pos Mp
  refine ⟨τp, ?_, ?_, ?_⟩
  · by_contra! h
    nlinarith
  · rw [ex]
    calc M⁻¹ ≤ (1/p.ε)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
      _ = p.ε := by simp
  · rw [ex, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have h := le_max_left (p.n*horizon p/τ) (1/p.ε)
    rw [← hM, div_le_iff₀ τp] at h
    linarith

lemma shadow (I : Instance p) (hp : spec.valid p) (dp : 0 < δ) (w : Point p)
    (safe : Safe (width p δ) I.val w) (k : ℕ) (hk : k ≤ horizon p) :
    ‖(soft I.val (scale p δ/p.R^2))^[k] w - (hard I.val)^[k] w‖ * p.R ≤
      width p δ * p.R^2 := by
  obtain ⟨τp, Qp, -, small⟩ := decay hp dp
  have ⟨⟨_, _, _, _, gp, gr⟩, _⟩ := hp
  have rp := gp.trans_le gr
  set q := scale p δ/p.R^2 with hq
  set b := width p δ * p.R^2 with hb
  set e := Real.exp (-(scale p δ*width p δ)) with he
  have qp : 0 < q := by positivity
  have qb : q*b = scale p δ*width p δ := by rw [hq, hb]; field_simp
  have ub (j : ℕ) (hj : j ≤ horizon p) : (j:ℝ)*(p.n*(e*p.R))*p.R ≤ b := by
    have hj' : (j:ℝ) ≤ horizon p := by exact_mod_cast hj
    calc (j:ℝ)*(p.n*(e*p.R))*p.R = j*(p.n*e)*p.R^2 := by ring
      _ ≤ horizon p*(p.n*e)*p.R^2 := by gcongr
      _ ≤ b := by
        rw [hb, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right small (by positivity)
  suffices h : ‖(soft I.val q)^[k] w - (hard I.val)^[k] w‖ ≤ (k:ℝ)*(p.n*(e*p.R)) from
    (mul_le_mul_of_nonneg_right h rp.le).trans (ub k hk)
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : k ≤ horizon p := by omega
    obtain ⟨c, _, hc⟩ := encoded I.val w k ht
    have e' (i) : 2*b ≤ |⟪(hard I.val)^[k] w, I.val i⟫| := by
      rw [hc, hb]
      linarith [safe i c]
    have bd := (mul_le_mul_of_nonneg_right (ih ht) rp.le).trans (ub k ht)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ, add_mul,
      one_mul]
    have ap := approx qp I bd e'
    rw [qb, ← he] at ap
    exact ap.trans (add_le_add (ih ht) le_rfl)

lemma safe_hit (I : Instance p) (hp : spec.valid p) (dp : 0 < δ) (y : Point p) (hy : ‖y‖ ≤ 1)
    (safe : Safe (width p δ) I.val (p.R • y)) (time : horizon p ≤ T) :
    draw p δ y ∉ failure I.val T := by
  obtain ⟨τp, Qp, small, -⟩ := decay hp dp
  have ⟨⟨_, _, ep, _, gp, gr⟩, _⟩ := hp
  have rp := gp.trans_le gr
  set Q := scale p δ with hQ
  set τ := width p δ with hτ
  set q := Q/p.R^2 with hq
  set w := p.R • y with hw'
  have hw : ‖w‖ ≤ p.R := by
    rw [hw', norm_smul, Real.norm_eq_abs, abs_of_pos rp]
    nlinarith [norm_nonneg y]
  obtain ⟨k, hk, he⟩ := hard_hit I hp w hw
  obtain ⟨c, _, hc⟩ := encoded I.val w k hk.le
  have bd := shadow I hp dp w safe k hk.le
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have qp : 0 < q := by positivity
  set v := (hard I.val)^[k] w with hv
  set u := (soft I.val q)^[k] w with hu
  have each (i : Fin p.n) : Real.log (1+Real.exp (-⟪q • u,I.val i⟫)) ≤ p.ε := by
    have e : 2*τ*p.R^2 ≤ |⟪v, I.val i⟫| := by have := safe i c; rwa [← hc] at this
    have vs : 0 ≤ ⟪v, I.val i⟫ := le_of_not_gt fun h =>
      (Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) he
    rw [abs_of_nonneg vs] at e
    have h := (abs_real_inner_le_norm (u-v) (I.val i)).trans
      ((mul_le_mul_of_nonneg_left (row_bound I i) (norm_nonneg _)).trans bd)
    rw [inner_sub_left, abs_le] at h
    have lo : Q*τ ≤ ⟪q • u,I.val i⟫ := by
      rw [real_inner_smul_left]
      have : τ*p.R^2 ≤ ⟪u,I.val i⟫ := by linarith
      calc Q*τ = q*(τ*p.R^2) := by rw [hq]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this qp.le
    have et : Real.exp (-⟪q • u,I.val i⟫) ≤ p.ε :=
      (Real.exp_le_exp.mpr (by linarith)).trans small
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-⟪q • u,I.val i⟫) by positivity)]
  have dr : draw p δ y = (positive (p.n*q), q • w) := by
    change (positive (p.n*Q/p.R^2), (Q/p.R) • y) = _
    rw [hq, hw', smul_smul, mul_div_assoc]
    congr 2
    field_simp
  rw [dr]
  change q • w ∉ miss I.val (positive (p.n*q)).val T
  rw [positive, dite_eq_left (mul_pos np qp), hit_iff]
  refine ⟨k, hk.le.trans time, ?_⟩
  rw [scaled, loss, div_le_iff₀ np, mul_comm]
  simpa [hu] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)

lemma ball_upper (I : Instance p) (hp : spec.valid p) (dp : 0 < δ) (time : horizon p ≤ T) :
    (ProbabilityMeasure.map (ball p) (draw p δ) : Measure (Seed p)) (failure I.val T) ≤
      ENNReal.ofReal (δ/2) := by
  have dm : Measurable (draw p δ) :=
    measurable_const.prodMk (measurable_const_smul _)
  change Measure.map (draw p δ) (ball p : Measure (Point p)) (failure I.val T) ≤ _
  rw [Measure.map_apply dm (failure_measurable _ _)]
  have sub : draw p δ ⁻¹' failure I.val T ⊆
      {y | ¬ Safe (width p δ) I.val (p.R • y)} ∪ (Metric.closedBall 0 1)ᶜ := by
    intro y hy
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_not, Set.mem_compl_iff, not_or,
      Metric.mem_closedBall, dist_zero_right] at h
    exact safe_hit I hp dp y h.2 h.1 time hy
  have out : (ball p : Measure (Point p)) (Metric.closedBall 0 1)ᶜ = 0 := by
    change ProbabilityTheory.cond volume _ _ = 0
    rw [ProbabilityTheory.cond_apply measurableSet_closedBall, Set.inter_compl_self,
      measure_empty, mul_zero]
  calc _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by rw [out, add_zero]; exact ball_bound I hp dp

lemma zero_step (hp : spec.valid p) (wide : Real.log (2/p.ε)/p.ε < p.n) :
    zeroStep p = LongTails.Algorithms.LogisticTargetLoss.lowStep (zeroStartParams p) := by
  obtain ⟨⟨_, _, _, el, _, _⟩, _⟩ := hp
  have n1 : ¬ Real.log 2 ≤ p.ε := not_le.mpr el
  have n2 : ¬ max (p.n:ℝ) (1/Real.sqrt p.ε) ≤ Real.log (2/p.ε)/p.ε := fun h =>
    absurd (wide.trans_le (le_max_left _ _)) (not_lt.mpr h)
  unfold zeroStep LongTails.Algorithms.LogisticTargetLoss.lowStep
    LongTails.Algorithms.SeparableLogisticLossGD.standardRate
  dsimp only [zeroStartParams]
  simp only [n1, n2, ite_false]

lemma room (hp : spec.valid p) (wide : Real.log (2/p.ε)/p.ε < p.n) :
    1/Real.sqrt p.ε ≤ (p.n:ℝ) := by
  obtain ⟨⟨_, _, ep, el, _, _⟩, _⟩ := hp
  refine le_trans ?_ wide.le
  have e1 : p.ε ≤ 1 := by linarith [Real.log_two_lt_d9]
  have l1 : 1 ≤ Real.log (2/p.ε) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ ep]
    nlinarith [Real.exp_one_lt_d9, Real.log_two_lt_d9]
  have s1 : Real.sqrt p.ε ≤ 1 := Real.sqrt_le_one.mpr e1
  have sp : 0 < Real.sqrt p.ε := Real.sqrt_pos.mpr ep
  rw [div_le_div_iff₀ sp ep, one_mul]
  nlinarith [Real.sq_sqrt ep.le]

lemma long_horizon (hp : spec.valid p) (fine : ¬ Real.log (2/p.ε)/p.ε < p.n) :
    horizon p ≤
      ⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊ := by
  obtain ⟨⟨n5, _, ep, el, gp, gr⟩, _⟩ := hp
  rw [not_lt] at fine
  have hn : (5:ℝ) ≤ p.n := by exact_mod_cast n5
  have e25 : p.ε < 2/5 := by
    by_contra! h
    have l5 : Real.log (2/p.ε) < 2 := by
      have : 2/p.ε ≤ 5 := by rw [div_le_iff₀ ep]; linarith
      refine (Real.log_le_log (by positivity) this).trans_lt ?_
      rw [Real.log_lt_iff_lt_exp (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have l0 : 0 ≤ Real.log (2/p.ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ ep]; linarith [Real.log_two_lt_d9])
    have : Real.log (2/p.ε)/p.ε ≤ 5/2*Real.log (2/p.ε) := by
      rw [div_le_iff₀ ep]; nlinarith
    linarith
  rw [min_eq_left fine]
  unfold LongTails.Algorithms.RandomLogisticBall.horizon
  apply Nat.ceil_mono
  have hd : 3 ≤ 2^17*(Real.log 2-p.ε) := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (p.R/p.γ)^2*(p.n:ℝ) by positivity)]

lemma probability_upper (I : Instance p) (hp : spec.valid p) (dp : 0 < δ) :
    let T := ⌈2^17*(p.R/p.γ)^2*(Real.log 2-p.ε)*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)⌉₊
    (law p δ : Measure (Seed p)) (failure I.val T) < ENNReal.ofReal δ := by
  intro T
  by_cases wide : Real.log (2/p.ε)/p.ε < p.n
  · have h : (law p δ : Measure (Seed p)) = Measure.dirac (positive (zeroStep p), 0) := by
      unfold law
      simp only [wide, ↓reduceIte]
      rfl
    have e : (positive (zeroStep p), (0:Point p)) ∉ failure I.val T := by
      rw [zero_step hp wide]
      exact coarse I hp (room hp wide)
    rw [h, Measure.dirac_apply' _ (failure_measurable _ _), Set.indicator_of_notMem e]
    exact ENNReal.ofReal_pos.mpr dp
  · have h : (law p δ : Measure (Seed p)) =
        (ProbabilityMeasure.map (ball p) (draw p δ) : Measure (Seed p)) := by
      unfold law
      simp only [wide, ↓reduceIte]
    rw [h]
    exact (ball_upper I hp dp (long_horizon hp wide)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff dp).mpr (by linarith))

end

end LongTails.Proofs.RandomLogistic
