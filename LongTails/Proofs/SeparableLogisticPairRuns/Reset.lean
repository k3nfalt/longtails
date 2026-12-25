import LongTails.Proofs.SeparableLogisticPairRuns.Return

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

namespace Medium

variable {F : Plan} {a : ℝ} {w : State} {j : ℕ}

lemma floor_y (G : Medium F) (ha : a ∈ Range) (t : ℕ) :
    0 ≤ (F.orb t a).y+(F.orb t a).z := by
  induction t with
  | zero => change (0:ℝ) ≤ 0+0; simp
  | succ t ih =>
    have s : 2*F.d ≤ F.S a := by
      apply le_trans _ (F.S_mem ha).1
      rw [le_div_iff₀ F.c0]
      linarith only [G.scale]
    rw [F.orb_succ]
    change 0 ≤ (F.next a (F.orb t a)).y + (F.next a (F.orb t a)).z
    rw [Plan.next_y,Plan.next_z]
    have p : 0 < (F.orb t a).p F.B a := wt_pos _
    have r : 0 < (F.orb t a).r F.B a := wt_pos _
    linarith only [ih,mul_pos F.d0 p,mul_le_mul_of_nonneg_right s r.le]

lemma cap (G : Medium F) (ha : a ∈ Range) (v : w.v ∈ F.I)
    (h : F.Bound j a w) (hj : j ≤ F.P) :
    w.y ≤ 2*F.L ∧ F.U a w ≤ 3*F.M := by
  have a0 : 0 < a := by linarith only [ha.1]
  have Y := w.mean_eq ha
  have y : w.y ≤ 2*F.L ∧ w.y ≤ F.A a + 1/F.B := by
    rcases le_total 0 w.y with y0 | y0
    · have m : 0 ≤ w.mean a := div_nonneg y0 (by linarith only [a0])
      have l : w.mean a ≤ w.y := by linarith only [Y,mul_nonneg m a0.le]
      have e : |w.gap a| ≤ 100*F.L+w.y := by
        unfold State.gap
        exact abs_le.mpr (by constructor <;> linarith only [m,l,abs_le.mp (F.I_mem v)])
      have g := mul_le_mul_of_nonneg_left e F.d0.le
      have d := mul_le_mul_of_nonneg_right F.thin y0
      have t := G.dL
      have z := (F.summands hj).2
      have p : 1/F.B ≤ F.L := div_le_div_of_nonneg_right (by linarith only [F.log_big]) F.B0.le
      unfold Plan.Bound Plan.Φ at h
      simp only [div_eq_mul_inv] at t z p h
      have bound : w.y ≤ 2*F.L := by linarith only [t,z,p,h,g,d,G.A_le ha,F.L0]
      have dl := mul_le_mul_of_nonneg_left bound F.d0.le
      rw [div_eq_mul_inv 1 F.B]
      exact ⟨bound,by linarith only [t,z,h,g,dl,inv_pos.mpr F.B0]⟩
    · exact ⟨by linarith only [y0,F.L0],
        y0.trans (add_nonneg (F.A_pos ha).le (one_div_pos.mpr F.B0).le)⟩
  refine ⟨y.1,?_⟩
  have l : F.B*w.mean a ≤ log F.M+1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+a by linarith only [a0])
    have e := mul_le_mul_of_nonneg_right y.2 F.B0.le
    rw [add_mul, F.A_eq,div_mul_cancel₀ _ F.B0.ne'] at e
    linarith only [e,congrArg (fun x => F.B*x) Y,a0]
  apply (exp_le_exp.mpr l).trans
  rw [exp_add,exp_log F.M0,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [exp_one_lt_d9]) F.M0.le

lemma gap_le (ha : a ∈ Range) (v : w.v ∈ F.I) (lo : -(1/1000) ≤ w.y) (hi : w.y ≤ 2*F.L) :
    |w.gap a| ≤ 2/1000 := by
  have h := div_le_self (abs_nonneg w.y) (show 1 ≤ 1+a by linarith only [ha.1])
  have m : |w.mean a| ≤ |w.y| := by
    unfold State.mean
    rw [abs_div,abs_of_pos (by linarith only [ha.1] : 0 < 1+a)]
    exact h
  have y : |w.y| ≤ 1/1000 := abs_le.mpr ⟨lo, by linarith only [hi,F.L_le]⟩
  unfold State.gap
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp (F.I_mem v),abs_le.mp (m.trans y),F.L_le])

lemma near (G : Medium F) (ha : a ∈ Range) (e : F.A a-F.d ≤ w.y) : √F.H ≤ F.U a w := by
  rw [Plan.U, ← log_le_iff_le_exp (sqrt_pos.mpr F.H0),log_sqrt F.H0.le]
  apply le_of_mul_le_mul_right _ (show 0 < 1+a by linarith only [ha.1])
  have m := mul_le_mul_of_nonneg_right e F.B0.le
  rw [sub_mul,F.A_eq] at m
  have x := mul_le_mul_of_nonneg_right F.log_M (by linarith only [ha.1] : 0 ≤ 1+a)
  have p := mul_pos (show 0 < a by linarith only [ha.1])
    (show 0 < log F.H by linarith only [F.log_big])
  linarith only [m,x,p,G.β_le,F.log_big,congrArg (fun x => F.B*x) (w.mean_eq ha)]

lemma overshoot (G : Medium F) (ha : a ∈ Range) (v : w.v ∈ F.I) (v' : (F.next a w).v ∈ F.I)
    (e : w.y ≤ F.A a) : (F.next a w).y ≤ F.A a + (2/10)/F.B := by
  by_cases E : w.y ≤ F.A a-F.d
  · exact (F.drift a w).2.trans (by
      linarith only [E,div_pos (by norm_num : (0:ℝ)<2/10) F.B0])
  have U := G.near ha (not_le.mp E).le
  have u := one_div_le_one_div_of_le (sqrt_pos.mpr F.H0) U
  have either : w.p F.B a ≤ 1/√F.H ∨ w.q F.B ≤ 1/√F.H := by
    rcases le_total w.v (w.mean a) with m | m
    · left
      apply (above (w := w) (a := a) ?_).trans u
      unfold State.x
      linarith only [w.mean_eq ha, mul_le_mul_of_nonneg_left m (by linarith only [ha.1] : 0 ≤ a)]
    · exact Or.inr ((above m).trans u)
  have r : 0 ≤ w.r F.B a := (wt_pos _).le
  have p : 0 ≤ w.p F.B a := (wt_pos _).le
  have bound : w.p F.B a ≤ 7*(1/√F.H+102*F.L) := by
    rcases either with k | k
    · linarith only [k,p,F.L0]
    · have l : -2/F.B ≤ (F.next a w).v := v'.1
      rw [neg_div,Plan.next_v] at l
      have g : 2/F.B ≤ F.L := div_le_div_of_nonneg_right (by linarith only [F.log_big]) F.B0.le
      linarith only [l,g,v.2,k,p,mul_le_mul_of_nonneg_right ha.1 (add_nonneg p r),r,F.L0]
  have b : F.B*F.d*(1/√F.H) ≤ 1/10^20 := by
    rw [← mul_div_assoc, mul_one,div_le_iff₀ (sqrt_pos.mpr F.H0)]
    have g := log_le_sub_one_of_pos (sqrt_pos.mpr F.H0)
    rw [log_sqrt F.H0.le] at g
    linarith only [G.β_le,g,sqrt_pos.mpr F.H0]
  have c : F.B*F.d*F.L ≤ 1/10^40 := by
    linarith only [G.d_log,congrArg (fun x => F.d*x) F.L_eq]
  have small : F.d*w.p F.B a ≤ (2/10)/F.B := by
    rw [le_div_iff₀ F.B0]
    linarith only [mul_le_mul_of_nonneg_left bound (mul_pos F.B0 F.d0).le,b,c]
  rw [Plan.next_y]
  linarith only [small,e,mul_nonneg F.d0.le r]

lemma simple (h : w.y ≤ F.A a+(2/10)/F.B) : F.Bound j a w := by
  have e := mul_nonneg F.d0.le (abs_nonneg (w.gap a))
  have p : 0 ≤ 10*F.d*j/F.M :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) F.d0.le) (Nat.cast_nonneg _)) F.M0.le
  unfold Plan.Bound Plan.Φ
  linarith only [h,e,p]

lemma advance (G : Medium F) (ha : a ∈ Range) (v : w.v ∈ F.I) (v' : (F.next a w).v ∈ F.I)
    (y : -(1/1000) ≤ w.y) (h : F.Bound j a w) (hj : j ≤ F.P) :
    F.Bound (j+1) a (F.next a w) := by
  rcases le_total w.y (F.A a) with e | e
  · exact simple (G.overshoot ha v v' e)
  obtain ⟨hi,u⟩ := G.cap ha v h hj
  have g := G.gap ha (gap_le ha v y hi) u
  have m : F.M ≤ F.U a w := by
    rw [Plan.U,← log_le_iff_le_exp F.M0]
    apply le_of_mul_le_mul_right _ (show 0 < 1+a by linarith only [ha.1])
    linarith only [congrArg (fun x => F.B*x) (w.mean_eq ha),F.A_eq a,
      mul_le_mul_of_nonneg_right e F.B0.le]
  have x := g.trans (div_le_div_of_nonneg_left (by linarith only [F.d0]) F.M0 m)
  unfold Plan.Bound at h ⊢
  push_cast
  simp only [div_eq_mul_inv] at h x ⊢
  linarith only [h,x]

end Medium

end LongTails.Proofs.SeparableLogisticPairRuns
