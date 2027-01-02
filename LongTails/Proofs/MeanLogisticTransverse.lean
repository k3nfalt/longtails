import LongTails.Proofs.MeanLogisticPacking

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

def collision (I : Instance p) (m : ℕ) (v : Point p) (i j : Fin p.n) : Prop :=
  |⟪v,I.val i⟫| ≤ m ∧ |⟪v,I.val j⟫| ≤ m ∧
  1 < (m:ℝ)^5 * ‖across (dir (I.val i)) (I.val j)‖

lemma collision_cost (hp : spec.valid p) (I : Instance p) (i j : Fin p.n)
    (kp : 0 < K) (km : K ≤ m) (T : ℕ) :
    let q := (m:ℝ)^8
    (vol p).real {v ∈ space p T q | collision I m v i j} ≤ unitCost p T q/K := by
  intro q
  have ⟨gp,_,_,hh⟩ := geom hp
  have mp : 0 < (m:ℝ) := by exact_mod_cast kp.trans_le km
  have qp : 0 < q := by unfold q; positivity
  let x := I.val i
  let y := I.val j
  let z := across (dir x) y
  let S := {v ∈ space p T q | collision I m v i j}
  have pos : 0 ≤ unitCost p T q/K := by unfold unitCost; positivity
  by_cases bad : 1 < (m:ℝ)^5 * ‖z‖
  swap
  · have e : S = ∅ := Set.eq_empty_of_forall_notMem fun v h => bad h.2.2.2
    change (vol p).real S ≤ _
    rw [e,measureReal_empty]
    exact pos
  have zp : 0 < ‖z‖ := pos_of_mul_pos_right (by linarith : 0 < (m:ℝ)^5 * ‖z‖) (by positivity)
  obtain ⟨u,hu,h⟩ := sep I gp
  let a := dir z
  have ha : ‖a‖ = 1 := dir_norm zp
  have ax : ⟪a,x⟫ = 0 := by
    rw [show a = ‖z‖⁻¹ • z from rfl,real_inner_smul_left,
      show ⟪z,x⟫ = 0 from perp (row_pos hp I i) y,mul_zero]
  have ay : ⟪a,y⟫ = ‖z‖ := project (row_pos hp I i) y zp
  let D := 6*(m:ℝ)/p.γ
  let W := 3*(m:ℝ)^6
  have dp : 0 < D := by unfold D; positivity
  have wp : 0 < W := by unfold W; positivity
  let A := Fin (m^7) × Fin (m^2)
  let f (b : A) := ((b.1.val:ℝ)*D) • u + ((b.2.val:ℝ)*W) • a
  apply divide_pack qp (by positivity)
  have card : q*K ≤ (Fintype.card A:ℝ) := by
    simp [A,q]
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr km : (K:ℝ) ≤ m)
      (by positivity : 0 ≤ (m:ℝ)^8)).trans_eq
    ring
  apply (mul_le_mul_of_nonneg_right card measureReal_nonneg).trans
  refine pack (S := S) (B := outer p T q) (finite_ball p _) ?_ f ?_ ?_
  · apply MeasurableSet.inter measurableSet_closedBall
    exact (measurableSet_le (show Measurable (fun v => |⟪v,x⟫|) by fun_prop) measurable_const).inter
      ((measurableSet_le (show Measurable (fun v => |⟪v,y⟫|) by fun_prop)
        measurable_const).inter (by
          have e : {_v : Point p | 1 < (m:ℝ)^5*‖z‖} = Set.univ := Set.eq_univ_of_forall fun _ => bad
          exact (congrArg MeasurableSet e).mpr MeasurableSet.univ))
  · intro w b hw
    apply shift_mem _ hw.1
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,ha,hu,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (b.1.val:ℝ)*D),
      abs_of_nonneg (by positivity : 0 ≤ (b.2.val:ℝ)*W)]
    have b1 : (b.1.val:ℝ) ≤ (m:ℝ)^7 := by exact_mod_cast b.1.isLt.le
    have b2 : (b.2.val:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast b.2.isLt.le
    apply (add_le_add (mul_le_mul_of_nonneg_right b1 dp.le)
      (mul_le_mul_of_nonneg_right b2 wp.le)).trans
    unfold D W q extra
    field_simp
    linarith
  intro w b c hb hc
  have sx (b : A) : ⟪w+f b,x⟫ = ⟪w,x⟫ + (b.1.val:ℝ)*(D*⟪u,x⟫) := by
    simp [f,inner_add_left,real_inner_smul_left,ax,mul_assoc]
  have sy (b : A) : ⟪w+f b,y⟫ =
      (⟪w,y⟫ + b.1.val*D*⟪u,y⟫) + (b.2.val:ℝ)*(W*‖z‖) := by
    simp [f,inner_add_left,real_inner_smul_left,ay,mul_assoc,add_assoc]
  have g : 2*(m:ℝ) < D * ⟪u,x⟫ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (h i) dp.le)
    unfold D
    field_simp
    linarith
  have e : b.1 = c.1 := unique_slot (a := ⟪w,x⟫) g
    (by rw [← sx]; exact hb.2.1) (by rw [← sx]; exact hc.2.1)
  have g' : 2*(m:ℝ) < W * ‖z‖ := by
    unfold W
    linarith only [mul_lt_mul_of_pos_left bad mp,mp]
  apply Prod.ext e
  apply unique_slot (a := ⟪w,y⟫ + b.1.val*D*⟪u,y⟫) g'
  · rw [← sy]; exact hb.2.2.1
  · rw [e,← sy]; exact hc.2.2.1

lemma transverse_small {u : ℝ} (_mp : 0 < (m:ℝ)) (h : (m:ℝ) ≤ |u|) :
    ((m:ℝ)^8 * slope u)*m^2 ≤ 10^10 := by
  have e : ((m:ℝ)/10)^10 ≤ Real.exp |u| := by
    apply (pow_le_pow_left₀ (by positivity) (show (m:ℝ)/10 ≤ Real.exp (m/10) by
      linarith [Real.add_one_le_exp ((m:ℝ)/10)]) 10).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith
  have b : slope u ≤ (Real.exp |u|)⁻¹ := by simpa [fade,Real.exp_neg] using (slope_range u).2
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (m:ℝ)^8))
    (by positivity : 0 ≤ (m:ℝ)^2)).trans
  field_simp
  linarith

lemma thin (hp : spec.valid p) (I : Instance p) {J : ℝ}
    (kp : 0 < K) (fit : ready p m K J)
    {v w : Point p} (clean : ∀ i j, ¬collision I m v i j)
    (eq : label I.val ((m:ℝ)^8) m (width p K) v = label I.val ((m:ℝ)^8) m (width p K) w)
    {u : Fin p.n → ℝ}
    (mid : ∀ i, min ⟪v,I.val i⟫ ⟪w,I.val i⟫ ≤ u i ∧ u i ≤ max ⟪v,I.val i⟫ ⟪w,I.val i⟫) :
    ∃ a : Point p, ‖a‖ = 1 ∧
      mass (fun i => across a (I.val i)) (fun i => (m:ℝ)^8 * slope (u i)) ≤ radius p K := by
  have ⟨km,_,dm,rm,_⟩ := fit
  have mp : 0 < (m:ℝ) := by exact_mod_cast kp.trans_le km
  obtain ⟨j,hj⟩ : ∃ j, ∀ i, |⟪v,I.val i⟫| ≤ m → |⟪v,I.val j⟫| ≤ m := by
    by_cases h : ∃ j, |⟪v,I.val j⟫| ≤ m
    · obtain ⟨j,h⟩ := h
      exact ⟨j,fun _ _ => h⟩
    exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  let a := dir (I.val j)
  have ha : ‖a‖ = 1 := dir_norm (row_pos hp I j)
  refine ⟨a,ha,?_⟩
  apply le_trans (b := ∑ _i : Fin p.n, width p K) _ (by simp [(controls hp kp).2.2.2.2])
  apply Finset.sum_le_sum
  intro i _
  let b := ‖across a (I.val i)‖
  have sp := slope_range (u i)
  have f := fade_range (u i)
  have sn : 0 ≤ slope (u i) := by linarith only [sp.1,f.1]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos mp)).mp
  by_cases h : |⟪v,I.val i⟫| ≤ m
  · have t : (m:ℝ)^5 * b ≤ 1 := le_of_not_gt fun e => clean j i ⟨hj i h,h,e⟩
    have b0 : 0 ≤ b := norm_nonneg _
    have r := pow_le_pow_left₀ (by positivity) t 2
    have s := mul_le_mul_of_nonneg_right (sp.2.trans f.2)
      (by positivity : 0 ≤ ((m:ℝ)^5*b)^2)
    change (m:ℝ)^8 * slope (u i) * b^2 * m^2 ≤ _
    linarith only [r,s,dm]
  have e := congrFun eq i
  simp only [label, Prod.mk.injEq,decide_eq_decide] at e
  have t := (fade_between e.1 (mid i).1 (mid i).2).2
  have h' := mt e.2.1.mpr h
  have g : (m:ℝ) ≤ |u i| := by
    unfold fade at t
    rcases le_max_iff.mp t with l|l <;> rw [Real.exp_le_exp] at l <;> linarith
  have r := mul_le_mul (transverse_small mp g)
    (pow_le_pow_left₀ (norm_nonneg _) ((across_le ha (I.val i)).trans (row_bound I i)) 2)
      (sq_nonneg _) (by norm_num)
  linarith only [r,rm]

end

end LongTails.Proofs.MeanLogistic
