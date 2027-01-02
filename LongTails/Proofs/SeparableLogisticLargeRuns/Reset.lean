import LongTails.Proofs.SeparableLogisticLargeRuns.Update

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

variable {F : Plan} {a b : ℝ} {w u : State}

structure Close (K J a b : ℝ) (w u : State) : Prop where
  par : |a-b| ≤ K
  v : |w.v-u.v-J| ≤ K
  y : |w.y-u.y| ≤ K
  z : |w.z-u.z| ≤ K

namespace Close

variable {K J D : ℝ}

lemma nonneg (T : Close K J a b w u) : 0 ≤ K := (abs_nonneg _).trans T.par

lemma mono (T : Close K J a b w u) {L : ℝ} (h : K ≤ L) : Close L J a b w u :=
  ⟨T.par.trans h, T.v.trans h, T.y.trans h, T.z.trans h⟩

lemma total (T : Close K J a b w u) : Close (K+|J|) 0 a b w u := by
  have h := le_add_of_nonneg_right (a := K) (abs_nonneg J)
  refine ⟨T.par.trans h, ?_, T.y.trans h, T.z.trans h⟩
  rw [sub_zero]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp T.v, abs_le.mp (le_refl |J|)])

lemma scores (T : Close K 0 a b w u) (ha : a ∈ Range) (hu : |u.v| ≤ 1) :
    |w.x a-u.x b| ≤ 5*K ∧ |w.v-u.v| ≤ 5*K ∧ |w.u a-u.u b| ≤ 5*K := by
  have v := T.v
  rw [sub_zero] at v
  have ax : |a*(w.v-u.v)| ≤ K := by
    rw [abs_mul, abs_of_pos (by linarith only [ha.1] : 0 < a)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha.2])).trans v
  have x : |(a-b)*u.v| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans T.par
  unfold State.x State.u
  refine ⟨abs_le.mpr ⟨?_,?_⟩, ?_, abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [abs_le.mp ax, abs_le.mp x, abs_le.mp T.y, abs_le.mp T.z, T.nonneg, v]

lemma advance (T : Close K J a b w u) (ha : a ∈ Range) (hb : b ∈ Range)
    (hK : K ≤ 2*D) {P Q : ℝ} (p : |w.p F.B a-u.p F.B b-P| ≤ D/10^8)
    (q : |w.q F.B-u.q F.B-Q| ≤ D/10^8) (r : |w.r F.B a-u.r F.B b| ≤ D/10^8)
    (hP : |P| ≤ D) :
    Close (K+D/10^6) (J+Q-a*P-(a-b)*(u.p F.B b+u.r F.B b)) a b
      (F.next a w) (F.next b u) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hP
  have A : 0 < a := by linarith only [ha.1]
  have ap : |a*(w.p F.B a-u.p F.B b-P)| ≤ D/10^8 := by
    rw [abs_mul,abs_of_pos A]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha.2])).trans p
  have ar : |a*(w.r F.B a-u.r F.B b)| ≤ D/10^8 := by
    rw [abs_mul,abs_of_pos A]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha.2])).trans r
  have tiny {x y : ℝ} (pos : 0 ≤ x) (sm : x ≤ 1/10^20) (e : |y| ≤ 4*D) :
      |x*y| ≤ D/10^8 := by
    rw [abs_mul,abs_of_nonneg pos]
    linarith only [mul_le_mul sm e (abs_nonneg _) (by norm_num),hD]
  have dy := tiny F.d0.le F.thin (y := (w.p F.B a-u.p F.B b)-2*(w.r F.B a-u.r F.B b))
    (abs_le.mpr (by constructor <;> linarith only [abs_le.mp p,abs_le.mp hP,abs_le.mp r,hD]))
  have dz := tiny (F.S_pos ha).le (F.S_le ha) (y := w.r F.B a-u.r F.B b)
    (r.trans (by linarith only [hD]))
  have ds : |(F.S a-F.S b)*u.r F.B b| ≤ D/10^8 := by
    rw [abs_mul,abs_of_pos (show 0 < u.r F.B b from wt_pos _)]
    apply (mul_le_of_le_one_right (abs_nonneg _) (wt_lt_one _).le).trans
    apply (S_change F ha hb).trans
    have sm : 200/F.c ≤ 1/10^20 := (div_le_iff₀ F.c0).mpr (by linarith only [F.high,F.big])
    linarith only [mul_le_mul sm (T.par.trans hK) (abs_nonneg _) (by norm_num),hD]
  refine ⟨T.par.trans (by linarith only [hD]), ?_, ?_, ?_⟩
  · rw [next_v, next_v]
    exact abs_le.mpr (by constructor <;>
      linarith only [abs_le.mp T.v,abs_le.mp ap,abs_le.mp ar,abs_le.mp q,hD])
  · rw [next_y, next_y]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp T.y, abs_le.mp dy, hD])
  · rw [next_z, next_z]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp T.z,abs_le.mp dz,abs_le.mp ds,hD])

lemma shift (T : Close K J a b w u) {L R : ℝ} (h : |J-R|+K ≤ L) :
    Close L R a b w u := by
  have hi : K ≤ L := by linarith only [abs_nonneg (J-R),h]
  refine ⟨T.par.trans hi, ?_, T.y.trans hi, T.z.trans hi⟩
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp T.v,abs_le.mp (le_refl |J-R|),h])

lemma grow (T : Close (D/100) J a b w u) (low : 15/100*D ≤ |J|) (high : |J| ≤ D) :
    Close (20*|w.v-u.v|) 0 a b w u := by
  apply T.total.mono
  have hj : |J| ≤ |w.v-u.v| + D/100 := by
    have t := abs_sub_le J (w.v-u.v) 0
    rw [sub_zero,sub_zero,abs_sub_comm J] at t
    linarith only [t,T.v]
  linarith only [hj, low, high, T.nonneg]

lemma grow_x (T : Close (D/100) J a b w u) (ha : a ∈ Range) (hu : |u.v| ≤ 1)
    (e : |J| = D) : Close (20*|w.x a-u.x b|) 0 a b w u := by
  apply T.total.mono
  have v : |J| ≤ |w.v-u.v| + D/100 := by
    have t := abs_sub_le J (w.v-u.v) 0
    rw [sub_zero,sub_zero,abs_sub_comm J] at t
    linarith only [t,T.v]
  have change : |(a-b)*u.v| ≤ D/100 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans T.par
  have ax : |a*(w.v-u.v)| ≤ |w.x a-u.x b|+2*(D/100) := by
    unfold State.x
    exact abs_le.mpr (by constructor <;>
      linarith only [abs_le.mp change, abs_le.mp T.y, abs_le.mp (le_refl |w.y-a*w.v-(u.y-b*u.v)|)])
  rw [abs_mul,abs_of_pos (show 0 < a by linarith only [ha.1])] at ax
  linarith only [ax, e, v, T.nonneg, mul_le_mul_of_nonneg_right ha.1 (abs_nonneg (w.v-u.v))]

lemma start (G : Large F) (ha : a ∈ Range) (hb : b ∈ Range) :
    Close (20*|(F.orb 2 a).v-(F.orb 2 b).v|) 0 a b (F.orb 2 a) (F.orb 2 b) := by
  let D := |a-b|
  have D0 : 0 ≤ D := abs_nonneg _
  have first : Close D (-(a-b)) a b (F.orb 1 a) (F.orb 1 b) := by
    rw [F.first, F.first]
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · change |1/2-a-(1/2-b)- -(a-b)| ≤ D
      ring_nf
      simpa only [abs_zero] using D0
    · exact (by change |-F.d/2- -F.d/2| ≤ D; simpa using D0)
    · change |F.S a/2-F.S b/2| ≤ D
      have e : 200/F.c ≤ 1 := (div_le_iff₀ F.c0).mpr (by linarith only [F.big,F.high])
      have l := (S_change F ha hb).trans (mul_le_of_le_one_left D0 e)
      exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp l,D0])
  have h := F.first_high ha
  have k := F.first_high hb
  have m := (first.total.mono (show D+|-(a-b)| ≤ 2*D by rw [abs_neg]; dsimp [D]; linarith))
  obtain ⟨x,v,z⟩ := m.scores ha (abs_le.mpr (by constructor <;> linarith only [k.v.1,k.v.2]))
  obtain ⟨av,ax,az⟩ := high_scores ha h
  obtain ⟨bv,bx,bz⟩ := high_scores hb k
  have h1 : F.d/10^4 ≤ 1/100 := by linarith only [F.thin]
  have p := G.same (Or.inr ⟨ax.trans (neg_le_neg h1), bx.trans (neg_le_neg h1)⟩) x
  have q := G.same (Or.inl ⟨h1.trans av,h1.trans bv⟩) v
  have r := G.same (Or.inr ⟨az.trans (neg_le_neg h1), bz.trans (neg_le_neg h1)⟩) z
  have up := first.advance ha hb (D := D) (by linarith) (P := 0) (Q := 0)
    (by rw [sub_zero]; exact p.trans (by linarith)) (by rw [sub_zero]; exact q.trans (by linarith))
    (r.trans (by linarith)) (by simpa)
  obtain ⟨_,pl,rl⟩ := F.high_weights hb k
  have pu : (F.orb 1 b).p F.B b < 1 := wt_lt_one _
  have ru : (F.orb 1 b).r F.B b < 1 := wt_lt_one _
  have e : |(a-b)*(2-((F.orb 1 b).p F.B b+(F.orb 1 b).r F.B b))| ≤ D/100 := by
    rw [abs_mul,abs_of_nonneg (by linarith only [pu,ru] :
      0 ≤ 2-((F.orb 1 b).p F.B b+(F.orb 1 b).r F.B b))]
    linarith only [mul_le_mul_of_nonneg_left (show 2-((F.orb 1 b).p F.B b+(F.orb 1 b).r F.B b)
      ≤ 1/100 by linarith only [pl,rl,F.ν_le]) D0]
  have v0 := abs_le.mp up.v
  have big : D ≤ |(F.next a (F.orb 1 a)).v - (F.next b (F.orb 1 b)).v| := by
    unfold D at *
    rcases le_total b a with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at *
      linarith only [v0,abs_le.mp e,neg_le_abs ((F.next a (F.orb 1 a)).v-(F.next b (F.orb 1 b)).v),h']
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at *
      linarith only [v0,abs_le.mp e,le_abs_self ((F.next a (F.orb 1 a)).v-(F.next b (F.orb 1 b)).v),h']
  rw [show F.orb 2 a = F.next a (F.orb 1 a) from F.orb_succ 1 a,show F.orb 2 b = F.next b (F.orb 1 b) from F.orb_succ 1 b]
  refine ⟨big.trans ?_, ?_, up.y.trans ?_, up.z.trans ?_⟩
  · change _ ≤ 20*|(F.next a (F.orb 1 a)).v-(F.next b (F.orb 1 b)).v|
    linarith only [big,D0]
  · rw [sub_zero]; linarith only [abs_nonneg (((F.frame a).next F.B (F.orb 1 a)).v -
      ((F.frame b).next F.B (F.orb 1 b)).v)]
  all_goals
    change _ ≤ 20*|(F.next a (F.orb 1 a)).v-(F.next b (F.orb 1 b)).v|
    linarith only [big,D0]

lemma active (T : Close (D/10^5) 0 a b w u) (ha : a ∈ Range) (hb : b ∈ Range)
    {P Q : ℝ} (p : |w.p F.B a-u.p F.B b-P| ≤ D/10^8)
    (q : |w.q F.B-u.q F.B-Q| ≤ D/10^8) (r : |w.r F.B a-u.r F.B b| ≤ D/10^8)
    (hP : |P| ≤ D) :
    Close (D/1000) (Q-a*P) a b (F.next a w) (F.next b u) := by
  have h := T.advance ha hb (by linarith only [T.nonneg]) p q r hP
  have m : u.p F.B b + u.r F.B b ≤ 2 := by
    linarith only [show u.p F.B b < 1 from wt_lt_one _, show u.r F.B b < 1 from wt_lt_one _]
  have z : 0 ≤ u.p F.B b + u.r F.B b := add_nonneg (wt_pos _).le (wt_pos _).le
  apply h.shift
  rw [show 0+Q-a*P-(a-b)*(u.p F.B b+u.r F.B b)-(Q-a*P) = -((a-b)*(u.p F.B b+u.r F.B b)) by ring,
    abs_neg,abs_mul,abs_of_nonneg z]
  linarith only [mul_le_mul T.par m z T.nonneg,T.nonneg]

lemma fire (G : Large F) (T : Close (D/1000) J a b w u) (ha : a ∈ Range) (hb : b ∈ Range)
    (h : High w) (k : High u) (e : |J| = D) :
    Close (D/100) J a b (F.next a w) (F.next b u) := by
  have D0 : 0 ≤ D := by linarith only [T.nonneg]
  have m := T.total.mono (show D/1000+|J| ≤ 2*D by linarith only [e,D0])
  obtain ⟨x,v,z⟩ := m.scores ha (abs_le.mpr (by constructor <;> linarith only [k.v.1,k.v.2]))
  obtain ⟨av,ax,az⟩ := high_scores ha h
  obtain ⟨bv,bx,bz⟩ := high_scores hb k
  have h1 : F.d/10^4 ≤ 1/100 := by linarith only [F.thin]
  have p := G.same (Or.inr ⟨ax.trans (neg_le_neg h1), bx.trans (neg_le_neg h1)⟩) x
  have q := G.same (Or.inl ⟨h1.trans av,h1.trans bv⟩) v
  have r := G.same (Or.inr ⟨az.trans (neg_le_neg h1), bz.trans (neg_le_neg h1)⟩) z
  have up := T.advance ha hb (D := D) (by linarith) (P := 0) (Q := 0)
    (by rw [sub_zero]; exact p.trans (by linarith)) (by rw [sub_zero]; exact q.trans (by linarith))
    (r.trans (by linarith)) (by simpa)
  apply up.shift
  rw [show J+0-a*0-(a-b)*(u.p F.B b+u.r F.B b)-J = -((a-b)*(u.p F.B b+u.r F.B b)) by ring,
    abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ u.p F.B b + u.r F.B b from
      add_nonneg (wt_pos _).le (wt_pos _).le)]
  have m : u.p F.B b + u.r F.B b ≤ 2 := by
    linarith only [show u.p F.B b < 1 from wt_lt_one _, show u.r F.B b < 1 from wt_lt_one _]
  linarith only [mul_le_mul_of_nonneg_left m (abs_nonneg (a-b)),T.par,D0]

end Close

end LongTails.Proofs.SeparableLogisticLargeRuns
