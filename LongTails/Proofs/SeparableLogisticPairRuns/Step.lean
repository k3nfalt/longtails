import LongTails.Proofs.SeparableLogisticPairRuns.Orbit

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

namespace Plan

variable (F : Plan)

noncomputable def ν := 1 / F.B^2
noncomputable def L := log F.H / F.B

lemma B_big : 10^170 ≤ F.B := by linarith only [F.step, F.big]
lemma ν0 : 0 < F.ν := div_pos (by norm_num) (pow_pos F.B0 2)

lemma steep : F.B * F.ν ≤ 1/10^20 := by
  have := F.B0
  unfold ν
  field_simp
  linarith only [F.B_big]

lemma ν_le : F.ν ≤ 1/10^20 :=
  (le_mul_of_one_le_left F.ν0.le (by linarith only [F.B_big])).trans F.steep

lemma log_big : 400 ≤ log F.H := by
  have h := log_le_log (by positivity) F.big
  rw [log_pow] at h
  have : exp 2 ≤ 10 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [exp_one_lt_d9, exp_pos 1]
  have t := log_le_log (exp_pos _) this
  rw [log_exp] at t
  norm_num at h
  linarith only [t, h]

lemma L0 : 0 < F.L := div_pos (by linarith only [F.log_big]) F.B0

lemma log_small {x : ℝ} (h : 10^170 ≤ x) : log x ≤ x / 10^60 := by
  have xp : 0 < x := by linarith
  have q : 10^80 ≤ √x := le_sqrt_of_sq_le (by linarith)
  have g := log_le_sub_one_of_pos (sqrt_pos.mpr xp)
  rw [log_sqrt xp.le] at g
  nlinarith only [q, g, sq_sqrt xp.le]

lemma L_le : F.L ≤ 1/10^20 := by
  rw [L, div_le_iff₀ F.B0]
  linarith only [F.step, log_small (x := F.H) (by linarith only [F.big]), F.B0]

lemma small : 3/F.H^2 < 1/10^10 := by
  rw [div_lt_iff₀ (pow_pos F.H0 2)]
  nlinarith only [F.big]

lemma sat : exp (-(F.B * (1/100))) ≤ F.ν := by
  rw [exp_neg, ν, ← one_div]
  apply one_div_le_one_div_of_le (pow_pos F.B0 2)
  rw [← log_le_iff_le_exp (pow_pos F.B0 2), log_pow]
  norm_num
  linarith only [log_small F.B_big, F.B0]

lemma cold {x b : ℝ} (h : b ≤ x) (e : exp (-(F.B*b)) ≤ F.ν) : wt (F.B*x) ≤ F.ν :=
  (wt_le_exp _).trans ((exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h F.B0.le))).trans e)

lemma hot {x b : ℝ} (h : x ≤ -b) (e : exp (-(F.B*b)) ≤ F.ν) : 1 - F.ν ≤ wt (F.B*x) := by
  have := F.cold (x := -x) (by linarith only [h] : b ≤ -x) e
  rw [mul_neg, ← wt_compl] at this
  linarith only [this]

noncomputable abbrev next (a : ℝ) (w : State) := (F.frame a).next F.B w

variable {a : ℝ} {w : State}

lemma next_v : (F.next a w).v = w.v + w.q F.B - a*(w.p F.B a + w.r F.B a) := rfl
lemma next_y : (F.next a w).y = w.y + F.d*(w.p F.B a - 2*w.r F.B a) := rfl
lemma next_z : (F.next a w).z = w.z + F.S a*w.r F.B a := rfl

lemma height (ha : a ∈ Range) (w : State) :
    w.z ≤ (F.next a w).z ∧ (F.next a w).z ≤ w.z + F.S a := by
  rw [next_z]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (F.S_pos ha).le (wt_pos _).le),
    add_le_add_right (mul_le_of_le_one_right (F.S_pos ha).le (wt_lt_one _).le) _⟩

lemma drift (a : ℝ) (w : State) :
    w.y - 2*F.d ≤ (F.next a w).y ∧ (F.next a w).y ≤ w.y + F.d := by
  have p : 0 < w.p F.B a := wt_pos _
  have P : w.p F.B a < 1 := wt_lt_one _
  have r : 0 < w.r F.B a := wt_pos _
  have R : w.r F.B a < 1 := wt_lt_one _
  rw [next_y]
  constructor <;> nlinarith only [p, P, r, R, F.d0]

structure High (w : State) : Prop where
  v : w.v ∈ Icc (25/100 : ℝ) (45/100)
  y : |w.y| ≤ 2/1000
  z : w.z ≤ 2/1000

lemma high_scores (ha : a ∈ Range) (h : High w) :
    1/100 ≤ w.v ∧ w.x a ≤ -(1/100) ∧ w.u a ≤ -(1/100) := by
  have av := mul_le_mul ha.1 h.v.1 (by norm_num) (by linarith only [ha.1])
  unfold State.x State.u
  obtain ⟨l, u⟩ := abs_le.mp h.y
  exact ⟨by linarith only [h.v.1], by linarith only [u, av], by linarith only [h.z, l, av]⟩

lemma high_weights (ha : a ∈ Range) (h : High w) :
    w.q F.B ≤ F.ν ∧ 1-F.ν ≤ w.p F.B a ∧ 1-F.ν ≤ w.r F.B a := by
  obtain ⟨v,x,u⟩ := high_scores ha h
  exact ⟨F.cold v F.sat, F.hot x F.sat, F.hot u F.sat⟩

lemma high_live (ha : a ∈ Range) (h : High w) : F.Live a w :=
  Or.inr (F.small.trans_le (by linarith only [(F.high_weights ha h).2.1, F.ν_le]))

lemma drop (ha : a ∈ Range) (h : High w) :
    |(F.next a w).v - (w.v-2*a)| ≤ 2*F.ν ∧ |(F.next a w).y - (w.y-F.d)| ≤ 3*F.d*F.ν ∧
    w.z + F.S a/2 ≤ (F.next a w).z := by
  obtain ⟨q,p,r⟩ := F.high_weights ha h
  have Q : 0 < w.q F.B := wt_pos _
  have P : w.p F.B a < 1 := wt_lt_one _
  have R : w.r F.B a < 1 := wt_lt_one _
  have A : 0 < a := by linarith only [ha.1]
  rw [next_v, next_y, next_z]
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, ?_⟩
  · nlinarith only [Q,P,R,F.ν0,A]
  · nlinarith only [q,p,r,A,ha.2,F.ν0]
  · nlinarith only [F.d0,p,R,F.ν0]
  · nlinarith only [F.d0,P,r,F.ν0]
  · nlinarith only [F.S_pos ha, show 1/2 ≤ w.r F.B a by linarith only [r, F.ν_le]]

lemma first (a : ℝ) : F.orb 1 a = ⟨1/2-a,-F.d/2,F.S a/2⟩ := by
  simp [orb, frame, Frame.orbit, Frame.next, State.q, State.p, State.r, State.x, State.u, wt]
  constructor
  · ring
  constructor <;> ring

lemma first_high (ha : a ∈ Range) : High (F.orb 1 a) := by
  rw [first]
  refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;> dsimp <;>
    linarith only [ha.1,ha.2,F.d0,F.thin,F.S_le ha]

lemma start (ha : a ∈ Range) :
    F.Past 2 a ∧ |(F.orb 2 a).v - (1/2-3*a)| ≤ 2*F.ν ∧
      |(F.orb 2 a).y + 3*F.d/2| ≤ 3*F.d*F.ν ∧ (F.orb 2 a).z ∈ Icc 0 (2*F.S a) := by
  have high := F.first_high ha
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · left
      change 3/F.H^2 < wt (F.B * 0)
      simp only [wt, mul_zero, exp_zero]
      linarith only [F.small]
    · exact F.high_live ha high
  · obtain ⟨v,y,z⟩ := F.drop ha high
    have u := (F.height ha (F.orb 1 a)).2
    rw [show F.orb 2 a = F.next a (F.orb 1 a) from F.orb_succ 1 a]
    have one : (F.orb 1 a).v = 1/2-a ∧ (F.orb 1 a).y = -F.d/2 ∧ (F.orb 1 a).z = F.S a/2 :=
      by rw [F.first]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨by rw [show 1/2-3*a = (F.orb 1 a).v - 2*a by rw [one.1]; ring]; exact v,
      by rw [show (F.next a (F.orb 1 a)).y + 3*F.d/2 =
        (F.next a (F.orb 1 a)).y - ((F.orb 1 a).y - F.d) by rw [one.2.1]; ring]; exact y,
      by linarith only [z, one.2.2, F.S_pos ha], by linarith only [u, one.2.2, F.S_pos ha]⟩

lemma start_cross {l r : ℝ} (hl : -(9/1000) ≤ l) (lr : l ≤ r) (hr : r ≤ 9/1000) :
    ∃ x y, Icc x y ⊆ Range ∧ Crossing (fun a => (F.orb 2 a).v) x y l r := by
  apply trim (by norm_num) (F.orb_cont 2).1 lr
  have v := abs_le.mp (F.start (a := 16/100) (by constructor <;> norm_num)).2.1
  have w := abs_le.mp (F.start (a := 17/100) (by constructor <;> norm_num)).2.1
  exact Or.inr ⟨by linarith only [hr,v.1,F.ν_le], by linarith only [hl,w.2,F.ν_le]⟩

end Plan

end LongTails.Proofs.SeparableLogisticPairRuns
