import LongTails.Proofs.SeparableLogisticPairRuns.Repeat

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

namespace Medium

variable {F : Plan} {a : ℝ} {w : State} {j : ℕ}

variable {i t : ℕ} {l r : ℝ}

structure Stage (F : Plan) (i j t : ℕ) (l r : ℝ) : Prop where
  sub : Icc l r ⊆ Range
  cross : Crossing (fun a => (F.orb t a).v) l r (-2/F.B) (100*F.L)
  past : ∀ a ∈ Icc l r, F.Past t a
  y : ∀ a ∈ Icc l r, F.Bound j a (F.orb t a)
  z : ∀ a ∈ Icc l r, (F.orb t a).z ≤ capZ F i j a

lemma Stage.start (F : Plan) : ∃ l r, Stage F 0 0 2 l r := by
  obtain ⟨l,r,h,c⟩ := F.start_cross (by
    rw [le_div_iff₀ F.B0]; linarith only [F.B_big]) F.window (by linarith only [F.L_le])
  refine ⟨l,r,h,c,fun a m => (F.start (h m)).1,fun a m => simple ?_,fun a m => ?_⟩
  · have y := (abs_le.mp (F.start (h m)).2.2.1).2
    have e := mul_le_mul_of_nonneg_left F.ν_le F.d0.le
    linarith only [y,e,F.d0,F.A_pos (h m),div_pos (by norm_num : (0:ℝ)<2/10) F.B0]
  · simp only [capZ,Nat.cast_zero,zero_div]
    linarith only [(F.start (h m)).2.2.2.2,F.S_pos (h m),F.L0]

lemma Stage.low (S : Stage F i j t l r) (G : Medium F) (ii : i ≤ F.N) (jj : j ≤ F.P)
    (h : a ∈ Icc l r) : -(1/1000) ≤ (F.orb t a).y := by
  have e := (S.z _ h).trans (capZ_le (S.sub h) ii jj)
  linarith only [e,G.floor_y (S.sub h) t]

lemma Stage.live (S : Stage F i j t l r) (G : Medium F) (jj : j ≤ F.P)
    (h : a ∈ Icc l r) : F.Past (t+1) a :=
  (S.past _ h).succ (G.live (S.sub h) (G.cap (S.sub h) (S.cross.inside _ h) (S.y _ h) jj).2)

lemma Stage.follow (S : Stage F i j t l r) (G : Medium F) (jj : j ≤ F.P)
    {x y : ℝ} (lo : -(1/10) ≤ x) (xy : x ≤ y) (hi : y ≤ 4/10) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Crossing (fun a => (F.orb (t+1) a).v) l' r' x y := by
  apply S.cross.follow ((F.orb_cont (t+1)).1.mono S.sub) xy
  refine Or.inr ⟨fun a h e => ?_,fun a h e => ?_⟩
  · rw [Plan.orb_succ]
    exact hi.trans (forward (S.sub h) e)
  · rw [Plan.orb_succ]
    exact (backward (S.sub h) e (G.cap (S.sub h) (S.cross.inside a h) (S.y _ h) jj).1).trans lo

lemma Stage.step (S : Stage F i j t l r) (G : Medium F) (ii : i ≤ F.N) (jj : j ≤ F.P) :
    ∃ l' r', Stage F i (j+1) (t+1) l' r' := by
  obtain ⟨l',r',h,c⟩ := S.follow G jj (by rw [le_div_iff₀ F.B0]; linarith only [F.B_big])
    F.window (by linarith only [F.L_le])
  refine ⟨l',r',h.trans S.sub,c,fun _ m => S.live G jj (h m),fun a m => ?_,fun a m => ?_⟩
  · have v := c.inside a m
    rw [Plan.orb_succ] at v ⊢
    exact G.advance (S.sub (h m)) (S.cross.inside _ (h m)) v (S.low G ii jj (h m)) (S.y _ (h m)) jj
  · rw [Plan.orb_succ]
    have v := S.cross.inside a (h m)
    exact capZ_step (S.sub (h m)) (G.cap (S.sub (h m)) v (S.y _ (h m)) jj).1 v (S.z _ (h m))

lemma Stage.back (S : Stage F i F.P t l r) (G : Medium F) (ii : i ≤ F.N) :
    ∃ l' r', Stage F (i+1) 0 (t+2) l' r' := by
  obtain ⟨x,y,h,c⟩ := S.follow G le_rfl (x := 30/100) (y := 38/100)
    (by norm_num) (by norm_num) (by norm_num)
  have e (a) (m : a ∈ Icc x y) : Plan.High (F.orb (t+1) a) ∧ F.Bound 0 a (F.orb (t+2) a) := by
    have v := c.inside a m
    rw [Plan.orb_succ] at v
    rw [Plan.orb_succ (t := t+1),Plan.orb_succ]
    exact G.restore (S.sub (h m)) (S.cross.inside _ (h m)) (S.low G ii le_rfl (h m)) (S.y _ (h m))
      ((S.z _ (h m)).trans (capZ_le (S.sub (h m)) ii le_rfl)) v
  have move (a) (m : a ∈ Icc x y) :
      |(F.orb (t+2) a).v - ((F.orb (t+1) a).v-2*a)| ≤ 2*F.ν := by
    rw [Plan.orb_succ (t := t+1)]
    exact (F.drop (S.sub (h m)) (e _ m).1).1
  obtain ⟨l',r',s,C⟩ := c.follow ((F.orb_cont (t+2)).1.mono (h.trans S.sub)) F.window (Or.inl
    ⟨fun a m g => by
      have lo : -(1/100) ≤ -2/F.B := by rw [le_div_iff₀ F.B0]; linarith only [F.B_big]
      linarith only [lo,g,abs_le.mp (move _ m),F.ν_le,(S.sub (h m)).1],
    fun a m g => by linarith only [g,abs_le.mp (move _ m),F.L_le,F.ν_le,(S.sub (h m)).2]⟩)
  refine ⟨l',r',s.trans (h.trans S.sub),C,fun a m => ?_,fun a m => (e _ (s m)).2,fun a m => ?_⟩
  · exact (S.live G le_rfl (h (s m))).succ (F.high_live (S.sub (h (s m))) (e _ (s m)).1)
  · rw [Plan.orb_succ (t := t+1), Plan.orb_succ]
    exact capZ_drop (S.sub (h (s m))) (S.z _ (h (s m)))

lemma alive (G : Medium F) : ∃ t : ℕ, F.c*F.H/10^74 ≤ (t:ℝ) ∧ ∃ a ∈ Range, F.Past t a := by
  apply Plan.repeat_runs (fun i t => ∃ l r, Stage F i 0 t l r) ⟨2,Stage.start F⟩
  · intro i ii t B
    have path (j : ℕ) (jj : j ≤ F.P) : ∃ l r, Stage F i j (t+j) l r := by
      induction j with
      | zero => exact B
      | succ j ih =>
        obtain ⟨l,r,S⟩ := ih (by omega)
        exact S.step G ii.le (by omega)
    obtain ⟨l,r,S⟩ := path F.P le_rfl
    exact ⟨t+F.P+2,by omega,S.back G ii.le⟩
  · rintro t ⟨l,r,S⟩
    have h := left_mem_Icc.mpr S.cross.order
    exact ⟨l,S.sub h,S.past _ h⟩

end Medium

end LongTails.Proofs.SeparableLogisticPairRuns
