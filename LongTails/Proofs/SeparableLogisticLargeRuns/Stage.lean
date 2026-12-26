import LongTails.Proofs.SeparableLogisticLargeRuns.Reset

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

variable {F : Plan} {a b : ℝ} {w u : State}

def test (first : Bool) (a : ℝ) (w : State) := if first then w.x a else w.v

noncomputable def read (F : Plan) (t : ℕ) (first : Bool) (a : ℝ) :=
  wt (F.B * test first a (F.orb t a))

lemma test_cont (F : Plan) (t : ℕ) (first : Bool) :
    ContinuousOn (fun a => test first a (F.orb t a)) Range := by
  obtain ⟨v,y,_⟩ := F.orb_cont t
  cases first
  · exact v
  · exact y.sub (continuousOn_id.mul v)

structure Stage (F : Plan) (t : ℕ) (first : Bool) (l r : ℝ) : Prop where
  sub : Icc l r ⊆ Range
  cross : Crossing (fun a => test first a (F.orb t a)) l r (-(F.d/10^4)) (F.d/10^4)
  past : ∀ a ∈ Icc l r, F.Past t a
  spread : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
    Close (20*|test first a (F.orb t a)-test first b (F.orb t b)|) 0 a b (F.orb t a) (F.orb t b)

structure Cut (F : Plan) (t : ℕ) (first : Bool) (l r lo hi : ℝ) : Prop where
  sub : Icc l r ⊆ Range
  cross : Crossing (read F t first) l r lo hi
  past : ∀ a ∈ Icc l r, F.Past (t+1) a
  spread : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
    Close (|read F t first a-read F t first b|/10^5) 0 a b (F.orb t a) (F.orb t b)

variable {t m : ℕ} {l r lo hi : ℝ} {first last : Bool}

lemma Stage.start (G : Large F) : ∃ l r, Stage F 2 false l r := by
  obtain ⟨l,r,h,c⟩ := F.start_cross (l := -(F.d/10^4)) (r := F.d/10^4)
    (by linarith only [F.thin]) (by linarith only [F.d0]) (by linarith only [F.thin])
  exact ⟨l,r,h,c,fun _ m => (F.start (h m)).1,fun _ m _ n => Close.start G (h m) (h n)⟩

lemma Stage.variation (A : Stage F t first l r) (h : a ∈ Icc l r) (k : b ∈ Icc l r) :
    |(F.orb t a).y-(F.orb t b).y| ≤ 4*F.d/1000 := by
  apply (A.spread _ h _ k).y.trans
  have s := A.cross.inside a h
  have u := A.cross.inside b k
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 20)]
  exact abs_le.mpr (by constructor <;> linarith only [s.1, s.2, u.1, u.2])

lemma Stage.cut (A : Stage F t first l r) (G : Large F)
    (hlo : F.d/100 ≤ lo) (h : lo ≤ hi) (hhi : hi ≤ 1-F.d/100) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Cut F t first l' r' lo hi := by
  have cont : ContinuousOn (read F t first) (Icc l r) :=
    (wt_cont.comp_continuousOn (continuousOn_const.mul (test_cont F t first))).mono A.sub
  obtain ⟨l',r',s,c⟩ := A.cross.follow cont h (Or.inr ⟨fun a _ e => by
    unfold read
    rw [e]
    exact (hhi.trans (by linarith only [G.tiny,F.d0])).trans (G.hot le_rfl), fun a _ e => by
    unfold read
    rw [e]
    exact (G.cold le_rfl).trans (by linarith only [G.tiny,F.d0,hlo])⟩)
  have mem (a) (m : a ∈ Icc l' r') : read F t first a ∈ Icc (F.d/100) (1-F.d/100) :=
    ⟨hlo.trans (c.inside _ m).1, (c.inside _ m).2.trans hhi⟩
  refine ⟨l',r',s,s.trans A.sub,c,fun a m => (A.past _ (s m)).succ ?_,fun a m b n => ?_⟩
  · have g := G.target.trans_le (mem a m).1
    cases first
    · exact Or.inl g
    · exact Or.inr g
  · apply (A.spread a (s m) b (s n)).mono
    have x := G.grow (mem a m) (mem b n)
    unfold read
    linarith only [x, abs_nonneg (test first a (F.orb t a) - test first b (F.orb t b))]

def Aim (F : Plan) (rev : Bool) (lo hi x y : ℝ) : Prop :=
  if rev then (x = lo → F.d/10^4 ≤ y) ∧ (x = hi → y ≤ -(F.d/10^4))
  else (x = lo → y ≤ -(F.d/10^4)) ∧ (x = hi → F.d/10^4 ≤ y)

lemma Cut.advance (C : Cut F t first l r lo hi) {rev : Bool}
    (past : ∀ a ∈ Icc l r, F.Past m a)
    (ends : ∀ a ∈ Icc l r, Aim F rev lo hi (read F t first a) (test last a (F.orb m a)))
    (spread : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
      Close (20*|test last a (F.orb m a)-test last b (F.orb m b)|) 0 a b (F.orb m a) (F.orb m b)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F m last l' r' := by
  obtain ⟨l',r',s,c⟩ := C.cross.follow ((test_cont F m last).mono C.sub)
    (by linarith only [F.d0] : -(F.d/10^4) ≤ F.d/10^4) (by
      cases rev
      · exact Or.inl ⟨fun a h => (ends a h).1, fun a h => (ends a h).2⟩
      · exact Or.inr ⟨fun a h => (ends a h).1, fun a h => (ends a h).2⟩)
  exact ⟨l',r',s,s.trans C.sub,c,fun a h => past a (s h),fun a h b k => spread a (s h) b (s k)⟩

def Quiet (F : Plan) (hot : Bool) (a : ℝ) (w : State) :=
  |w.v| ≤ 1 ∧ F.d/10^4 ≤ w.u a ∧ (if hot then w.x a ≤ -(F.d/10^4) else F.d/10^4 ≤ w.x a)

lemma Cut.q_move (C : Cut F t false l r lo hi) (G : Large F) {hot : Bool}
    (quiet : ∀ x ∈ Icc l r, Quiet F hot x (F.orb t x))
    (h : a ∈ Icc l r) (k : b ∈ Icc l r) :
    let Q := (F.orb t a).q F.B-(F.orb t b).q F.B
    Close (|Q|/1000) Q a b (F.orb (t+1) a) (F.orb (t+1) b) := by
  intro Q
  have T : Close (|Q|/10^5) 0 a b (F.orb t a) (F.orb t b) := C.spread _ h _ k
  obtain ⟨_,z,x⟩ := quiet a h
  obtain ⟨v',z',x'⟩ := quiet b k
  obtain ⟨dx,_,dz⟩ := T.scores (C.sub h) v'
  have p := G.same (by cases hot; exact Or.inl ⟨x,x'⟩; exact Or.inr ⟨x,x'⟩) dx
  have r := G.same (Or.inl ⟨z,z'⟩) dz
  have H := abs_nonneg Q
  have A := T.active (C.sub h) (C.sub k) (P := 0) (Q := Q)
    (by rw [sub_zero]; exact p.trans (by linarith))
    (by change |Q-Q| ≤ _; rw [sub_self, abs_zero]; linarith)
    (r.trans (by linarith)) (by simp)
  rw [mul_zero,sub_zero] at A
  rw [orb_succ,orb_succ]
  exact A

lemma Cut.p_move (C : Cut F t true l r lo hi) (G : Large F)
    (quiet : ∀ x ∈ Icc l r, |(F.orb t x).v| ≤ 1 ∧ F.d/10^4 ≤ (F.orb t x).u x ∧
      F.d/10^4 ≤ (F.orb t x).v)
    (h : a ∈ Icc l r) (k : b ∈ Icc l r) :
    Close (20*|(F.orb (t+1) a).v-(F.orb (t+1) b).v|) 0 a b (F.orb (t+1) a) (F.orb (t+1) b) := by
  let P := (F.orb t a).p F.B a-(F.orb t b).p F.B b
  have T : Close (|P|/10^5) 0 a b (F.orb t a) (F.orb t b) := C.spread _ h _ k
  obtain ⟨_,z,x⟩ := quiet a h
  obtain ⟨v',z',x'⟩ := quiet b k
  obtain ⟨_,dv,dz⟩ := T.scores (C.sub h) v'
  have q := G.same (Or.inl ⟨x,x'⟩) dv
  have r := G.same (Or.inl ⟨z,z'⟩) dz
  have H := abs_nonneg P
  have A := T.active (C.sub h) (C.sub k) (P := P) (Q := 0)
    (by change |P-P| ≤ _; rw [sub_self, abs_zero]; linarith)
    (by rw [sub_zero]; exact q.trans (by linarith)) (r.trans (by linarith)) le_rfl
  have ha := C.sub h
  rw [orb_succ,orb_succ]
  apply (A.mono (show |P|/1000 ≤ |P|/100 by linarith)).grow
  all_goals
    rw [zero_sub, abs_neg, abs_mul, abs_of_pos (show 0 < a by linarith only [ha.1])]
    nlinarith only [ha.1,ha.2,H]

end LongTails.Proofs.SeparableLogisticLargeRuns
