import LongTails.Proofs.SeparableLogisticPairRuns.Reset

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

namespace Medium

variable {F : Plan} {a : ℝ} {w : State} {j : ℕ}

variable {i t : ℕ} {l r : ℝ}

lemma wt_two : wt 2 ≤ 1/5 := by
  unfold wt
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith only [exp_one_gt_d9]

lemma forward (ha : a ∈ Range) (e : w.v = -2/F.B) : 4/10 ≤ (F.next a w).v := by
  have q : 4/5 ≤ w.q F.B := by
    rw [State.q,e,mul_div_cancel₀ _ F.B0.ne',← wt_compl]
    linarith only [wt_two]
  have k : -2/F.B ≥ -(1/100) := by
    rw [ge_iff_le,le_div_iff₀ F.B0]
    linarith only [F.B_big]
  have p : w.p F.B a + w.r F.B a ≤ 2 := by
    linarith only [show w.p F.B a < 1 from wt_lt_one _,show w.r F.B a < 1 from wt_lt_one _]
  rw [Plan.next_v]
  linarith only [k,e,q,mul_le_mul_of_nonneg_left p (by linarith only [ha.1] : 0 ≤ a),ha.2]

lemma backward (ha : a ∈ Range) (e : w.v = 100*F.L) (y : w.y ≤ 2*F.L) :
    (F.next a w).v ≤ -(1/10) := by
  have v : F.B*w.v ≥ 100 := by linarith only [congrArg (fun x => F.B*x) e,F.L_eq,F.log_big]
  have av := mul_le_mul_of_nonneg_right ha.1 (show 0 ≤ w.v by linarith only [e,F.L0])
  have x : 100 ≤ -(F.B*w.x a) := by
    unfold State.x
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [av,e,y] :
      w.y-a*w.v ≤ -14*F.L) F.B0.le,F.L_eq,F.log_big]
  have p : 99/100 ≤ w.p F.B a := by
    unfold State.p
    have m := wt_anti x
    rw [← wt_compl] at m
    linarith only [m,mul_wt_le 100]
  have q : w.q F.B ≤ 1/100 := by unfold State.q; linarith only [wt_anti v,mul_wt_le 100]
  have r : 0 < w.r F.B a := wt_pos _
  rw [Plan.next_v]
  have g := mul_le_mul ha.1 (le_add_of_le_of_nonneg p r.le) (by norm_num) (by linarith only [ha.1])
  linarith only [g,e,F.L_le,q]

lemma restore (G : Medium F) (ha : a ∈ Range) (v : w.v ∈ F.I)
    (low : -(1/1000) ≤ w.y) (h : F.Bound F.P a w) (z : w.z ≤ 1/1000)
    (jump : (F.next a w).v ∈ Icc (30/100 : ℝ) (38/100)) :
    Plan.High (F.next a w) ∧ F.Bound 0 a (F.next a (F.next a w)) := by
  have y := (G.cap ha v h le_rfl).1
  have W := gap_le ha v low y
  obtain ⟨lo,hi⟩ := F.drift a w
  have H : Plan.High (F.next a w) := by
    refine ⟨⟨by linarith only [jump.1], by linarith only [jump.2]⟩,
      abs_le.mpr ⟨?_,?_⟩,(F.height ha w).2.trans ?_⟩
    · linarith only [lo,low,F.thin]
    · linarith only [hi,y,F.L_le,F.thin]
    · linarith only [z,F.S_le ha]
  refine ⟨H,simple ?_⟩
  have ret := (abs_le.mp (F.drop ha H).2.1).2
  have n := mul_le_mul_of_nonneg_left F.ν_le F.d0.le
  rcases le_total w.y (F.A a) with u | u
  · have err : 3*F.d*F.ν ≤ (2/10)/F.B := by
      rw [le_div_iff₀ F.B0]
      linarith only [mul_le_mul_of_nonneg_left F.steep F.d0.le,F.thin]
    linarith only [ret,hi,u,err]
  · have q : 29/100 ≤ w.q F.B := by
      have e := jump.1
      rw [Plan.next_v] at e
      have r : 0 < w.p F.B a + w.r F.B a := add_pos (wt_pos _) (wt_pos _)
      linarith only [e,mul_pos (by linarith only [ha.1] : 0 < a) r,v.2,F.L_le]
    have V : F.B*w.v ≤ 2 := by
      by_contra! bad
      exact (not_lt_of_ge ((wt_anti bad.le).trans wt_two)) (by
        change _ < w.q F.B; linarith only [q])
    have X : 10 ≤ F.B*w.x a := by
      unfold State.x
      have A := mul_le_mul_of_nonneg_left V (show 0 ≤ a by linarith only [ha.1])
      have e : 0 < log F.M := by linarith only [F.log_M,F.log_big]
      linarith only [A,F.log_M,F.log_big,F.A_eq a,ha.2, mul_le_mul_of_nonneg_right u F.B0.le,
        mul_pos (by linarith only [ha.1] : 0 < a) e]
    have p : w.p F.B a ≤ 1/10 := by unfold State.p; linarith only [wt_anti X,mul_wt_le 10]
    have r : 0 < w.r F.B a := wt_pos _
    have b : w.y ≤ F.A a+(2/10)/F.B + 3*F.d/100 := by
      unfold Plan.Bound Plan.Φ at h
      linarith only [h,(F.summands (le_refl F.P)).1,mul_le_mul_of_nonneg_left W F.d0.le,F.d0]
    have y0 : (F.next a w).y ≤ w.y+F.d/10 := by
      rw [Plan.next_y]
      nlinarith only [p,r,F.d0]
    linarith only [ret,y0,b,n,F.d0]

noncomputable def capZ (F : Plan) (i j : ℕ) (a : ℝ) :=
  100*F.L+(3+4*(i:ℝ)+(j:ℝ)/F.H)*F.S a

lemma capZ_le (ha : a ∈ Range) (ii : i ≤ F.N) (jj : j ≤ F.P) :
    capZ F i j a ≤ 1/1000 := by
  have h : (j:ℝ)/F.H ≤ 1 := by
    rw [div_le_iff₀ F.H0]
    linarith only [(Nat.cast_le.mpr jj).trans F.P_le,F.H0]
  unfold capZ
  linarith only [F.Z_le ha,F.S_le ha,F.L_le,mul_le_mul_of_nonneg_right h (F.S_pos ha).le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ii : (i:ℝ) ≤ F.N) (F.S_pos ha).le]

lemma capZ_step (ha : a ∈ Range) (y : w.y ≤ 2*F.L) (v : w.v ∈ F.I)
    (z : w.z ≤ capZ F i j a) : (F.next a w).z ≤ capZ F i (j+1) a := by
  unfold capZ at z ⊢
  push_cast
  rcases le_total w.z (100*F.L) with small | big
  · have s := F.S_pos ha
    have p := div_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) F.H0.le
    linarith only [small,(F.height ha w).2,s,mul_nonneg p s.le,mul_nonneg (Nat.cast_nonneg i) s.le]
  · have x : 2*log F.H ≤ F.B*w.u a := by
      have h := mul_le_mul_of_nonneg_left v.2 (by linarith only [ha.1] : 0 ≤ a)
      have k := mul_le_mul_of_nonneg_right ha.2 F.L0.le
      have e : 2*F.L ≤ w.u a := by unfold State.u; linarith only [h,k,v.2,y,big,F.L0]
      linarith only [mul_le_mul_of_nonneg_left e F.B0.le,F.L_eq]
    have r : w.r F.B a ≤ 1/F.H := by
      apply (wt_le_exp _).trans
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le F.H0 ((log_le_iff_le_exp F.H0).mp (by
        linarith only [x,F.log_big]))
    rw [Plan.next_z]
    have g := mul_le_mul_of_nonneg_left r (F.S_pos ha).le
    simp only [div_eq_mul_inv] at g z ⊢
    linarith only [z,g]

lemma capZ_drop (ha : a ∈ Range) (z : w.z ≤ capZ F i F.P a) :
    (F.next a (F.next a w)).z ≤ capZ F (i+1) 0 a := by
  have h : (F.P:ℝ)/F.H ≤ 1 := by
    rw [div_le_iff₀ F.H0]
    linarith only [F.P_le,F.H0]
  unfold capZ at z ⊢
  simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_div]
  linarith only [z,(F.height ha w).2,(F.height ha (F.next a w)).2,
    F.S_pos ha,mul_le_mul_of_nonneg_right h (F.S_pos ha).le]

end Medium

end LongTails.Proofs.SeparableLogisticPairRuns
