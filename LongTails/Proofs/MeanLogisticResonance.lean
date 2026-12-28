import LongTails.Proofs.MeanLogisticPacking

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

open Real

lemma exp_slack {h x : ℝ} (hp : 0 < h) (hu : h ≤ 1) (hx : h ≤ |x|) :
    1 + x + h^2/16 ≤ exp x := by
  have e : h/4 ≤ |exp (x/2) - 1| := by
    rcases le_abs.mp hx with a|a
    · apply le_trans _ (le_abs_self _)
      linarith [add_one_le_exp (x/2)]
    apply le_trans _ (neg_le_abs _)
    have t : 1+h/2 ≤ exp (-(x/2)) := by linarith [add_one_le_exp (-(x/2))]
    have m := mul_le_mul_of_nonneg_left t (exp_pos (x/2)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at m
    have b : (1+h/2)*(exp (x/2) - (1-h/4)) ≤ 0 := by nlinarith
    linarith only [nonpos_of_mul_nonpos_right b (by positivity)]
  have b := pow_le_pow_left₀ (by positivity) e 2
  rw [sq_abs] at b
  have r : exp x = exp (x/2)^2 := by rw [sq,← exp_add,add_halves]
  linarith only [r,b,add_one_le_exp (x/2)]

abbrev Signs (p : Params) := Fin p.n → Bool

def signedRate (x : Rows p) (u : Point p) (s : Signs p) (i : Fin p.n) :=
  if s i then -⟪u,x i⟫ else ⟪u,x i⟫

def model (x : Rows p) (q : ℝ) (s : Signs p) (v : Point p) :=
  ∑ i, q*‖x i‖^2*exp (signedRate x v s i)

def drift (x : Rows p) (q : ℝ) (s : Signs p) (u v : Point p) :=
  ∑ i, q*‖x i‖^2*exp (signedRate x v s i)*signedRate x u s i

def bandSet (x : Rows p) (q r : ℝ) (T : ℕ) (u : Point p) (s : Signs p) (b : Bool) :=
  {v ∈ space p T q | (1-4*r ≤ model x q s v ∧ model x q s v ≤ 1+40*r) ∧
    (if b then 0 ≤ drift x q s u v else drift x q s u v ≤ 0)}

lemma rate_cont (x : Rows p) (s : Signs p) (i : Fin p.n) :
    Continuous (fun v => signedRate x v s i) := by
  unfold signedRate
  by_cases h : s i <;> simp only [h,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

lemma band_meas (x : Rows p) (q r : ℝ) (T : ℕ) (u : Point p) (s : Signs p) (b : Bool) :
    MeasurableSet (bandSet x q r T u s b) := by
  have m : Continuous (model x q s) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp (rate_cont x s i))
  have a : Continuous (drift x q s u) := continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (Real.continuous_exp.comp (rate_cont x s i))).mul continuous_const
  apply MeasurableSet.inter measurableSet_closedBall
  apply MeasurableSet.inter ((measurableSet_le measurable_const m.measurable).inter
    (measurableSet_le m.measurable measurable_const))
  cases b
  · exact measurableSet_le a.measurable measurable_const
  exact measurableSet_le measurable_const a.measurable

lemma bend {q t h : ℝ} {u : Point p} (x : Rows p) (s : Signs p)
    (qp : 0 < q) (hp : 0 < h) (hu : h ≤ 1) (g : ∀ i, h ≤ |t * ⟪u,x i⟫|)
    (v : Point p) :
    (1+h^2/16)*model x q s v + t * drift x q s u v ≤ model x q s (v+t • u) := by
  unfold model drift
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have b : h ≤ |t*signedRate x u s i| := by
    unfold signedRate
    split <;> simpa using g i
  have e : signedRate x (v+t • u) s i =
      signedRate x v s i + t*signedRate x u s i := by
    unfold signedRate
    split <;> rw [inner_add_left,real_inner_smul_left]; ring
  rw [e,exp_add]
  linarith only [mul_le_mul_of_nonneg_left (exp_slack hp hu b)
    (by positivity : 0 ≤ q*‖x i‖^2*exp (signedRate x v s i))]

lemma drift_neg {q t : ℝ} {u v : Point p} {x : Rows p} {s : Signs p} {b : Bool}
    (gp : 0 < p.γ) (qp : 0 < q) (kp : 0 < K) (g : ∀ i, p.γ/2 ≤ ⟪u,x i⟫)
    (ht : 1 ≤ |t| * K)
    (hv : v ∈ bandSet x q (radius p K) T u s b)
    (hw : v+t • u ∈ bandSet x q (radius p K) T u s b) :
    t * drift x q s u v < 0 := by
  let h := min (p.γ/2) 1 / K
  have h0 : 0 < h := by unfold h; positivity
  have h1 : h ≤ 1 := by
    have e : 1 ≤ (K:ℝ) := by exact_mod_cast kp
    unfold h
    rw [div_le_iff₀ (by positivity)]
    linarith [min_le_right (p.γ/2) 1]
  have e : radius p K = h^2/10000 := by unfold h radius; ring
  have a (i) : h ≤ |t*⟪u,x i⟫| := by
    rw [abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left ((g i).trans (le_abs_self _)) (abs_nonneg t))
    unfold h
    rw [div_le_iff₀ (by positivity)]
    linarith only [min_le_left (p.γ/2) 1,mul_le_mul_of_nonneg_right ht gp.le]
  have d := bend x s qp h0 h1 a v
  have lo := hv.2.1.1
  have hi := hw.2.1.2
  rw [e] at lo hi
  have l : 1/2 ≤ model x q s v := by nlinarith
  linarith only [d,lo,hi,mul_le_mul_of_nonneg_right l (sq_nonneg h),sq_pos_of_pos h0]

lemma band_cost (hp : spec.valid p) (I : Instance p) {u : Point p}
    (hu : ‖u‖ = 1) (g : ∀ i, p.γ/2 ≤ ⟪u,I.val i⟫)
    (mp : 0 < m) (kp : 0 < K) (s : Signs p) (b : Bool) (T : ℕ) :
    let q := (m:ℝ)^8
    (vol p).real (bandSet I.val q (radius p K) T u s b) ≤ unitCost p T q/K := by
  intro q
  have ⟨gp,_,_,hh⟩ := geom hp
  let f := fun i : Fin (m^8*K) => ((i.val:ℝ)/K) • u
  have qp : 0 < q := by unfold q; positivity
  have kp' : (0:ℝ) < K := by positivity
  apply divide_pack qp kp'
  conv_lhs => lhs; rw [show q*K = (Fintype.card (Fin (m^8*K)) : ℝ) by simp [q]]
  refine pack (B := outer p T q) (finite_ball p _) (band_meas _ _ _ _ _ _ _) f ?_ ?_
  · intro z i hi
    apply shift_mem _ hi.1
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hu,mul_one]
    have e : (i.val:ℝ)/K ≤ q := by
      rw [div_le_iff₀ kp']
      unfold q
      exact_mod_cast i.isLt.le
    exact e.trans (le_mul_of_one_le_right qp.le (by
      unfold extra
      linarith [show 0 ≤ (8+4*H p)/p.γ by positivity]))
  intro w i j hi hj
  by_contra diff
  have l : 1 ≤ |(j.val:ℝ) - i.val| := by
    rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => diff (Fin.ext e.symm)) with h|h
    · have a : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
      exact (show 1 ≤ -((j.val:ℝ) - i.val) by linarith).trans (neg_le_abs _)
    have a : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    exact (show 1 ≤ (j.val:ℝ) - i.val by linarith).trans (le_abs_self _)
  let t := ((j.val:ℝ)-i.val)/K
  have ht : 1 ≤ |t| * K := by
    rw [show t = ((j.val:ℝ)-i.val)/K from rfl, abs_div,abs_of_pos kp',div_mul_cancel₀ _ kp'.ne']
    exact l
  have e : w + f i + t • u = w + f j := by
    unfold f t
    rw [add_assoc, ← add_smul, sub_div, add_sub_cancel]
  have e' : w + f j + (-t) • u = w + f i := by rw [← e, neg_smul,add_neg_cancel_right]
  have a := drift_neg gp qp kp g ht hi (by rw [e]; exact hj)
  have c := drift_neg gp qp kp g (t := -t) (by rwa [abs_neg]) hj (by rw [e']; exact hi)
  have r := hi.2.2
  have l := hj.2.2
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at r l
  · rcases le_total t 0 with h|h
    · exact a.not_ge (mul_nonneg_of_nonpos_of_nonpos h r)
    exact c.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h) l)
  rcases le_total t 0 with h|h
  · exact c.not_ge (mul_nonneg (neg_nonneg.mpr h) l)
  exact a.not_ge (mul_nonneg h r)

lemma band_cover {q r : ℝ} (x : Rows p) (u : Point p) {v : Point p}
    (hv : v ∈ space p T q) (lo : 1-4*r ≤ proxy x q v) (hi : proxy x q v ≤ 1+40*r) :
    ∃ s b, v ∈ bandSet x q r T u s b := by
  let s := fun i => decide (0 ≤ ⟪v,x i⟫)
  have e : model x q s v = proxy x q v := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ ⟪v,x i⟫
    · simp [signedRate,s,h,weight,fade,abs_of_nonneg]
    simp [signedRate,s,h,weight,fade,abs_of_neg (lt_of_not_ge h)]
  refine ⟨s,decide (0 ≤ drift x q s u v),hv,by rw [e]; exact ⟨lo,hi⟩,?_⟩
  by_cases h : 0 ≤ drift x q s u v
  · simp [h]
  simp [h,le_of_not_ge h]

end

end LongTails.Proofs.MeanLogistic
