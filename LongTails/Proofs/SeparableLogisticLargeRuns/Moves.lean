import LongTails.Proofs.SeparableLogisticLargeRuns.Stage

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

variable {F : Plan} {a b : ℝ} {w u : State}

variable {l r : ℝ} {t : ℕ} {hot : Bool}

def level (hot : Bool) : ℝ := if hot then 1 else 0

lemma level_mem (hot : Bool) : 0 ≤ level hot ∧ level hot ≤ 1 := by
  cases hot <;> simp [level]

structure Ready (F : Plan) (hot : Bool) (a : ℝ) (w : State) : Prop where
  y : |w.y| ≤ 2*F.d
  z : w.z ≤ 1/1000
  R : F.d/10^4 ≤ w.u a
  X : if hot then w.x a ≤ -(F.d/10^4) else F.d/10^4 ≤ w.x a

lemma Stage.v (A : Stage F t false l r) (h : a ∈ Icc l r) : |(F.orb t a).v| ≤ F.d/10^4 :=
  abs_le.mpr (A.cross.inside _ h)

lemma Ready.quiet (H : Ready F hot a w) (v : |w.v| ≤ F.d/10^4) : Quiet F hot a w :=
  ⟨v.trans (by linarith only [F.thin]),H.R,H.X⟩

lemma Ready.move (H : Ready F hot a w) (G : Large F) (ha : a ∈ Range) :
    |(F.next a w).v-(w.v+w.q F.B-a*level hot)| ≤ F.ν ∧
    |(F.next a w).y-(w.y+F.d*level hot)| ≤ 3*F.d*F.ν ∧
    (F.next a w).z ∈ Icc w.z (w.z+F.S a*F.ν) := by
  have p : |w.p F.B a-level hot| ≤ F.ν := by
    have b := H.X
    cases hot
    · change |w.p F.B a-0| ≤ F.ν
      rw [sub_zero,abs_of_pos (show 0 < w.p F.B a from wt_pos _)]
      exact G.cold b
    · have m : 1-F.ν ≤ w.p F.B a := G.hot b
      change |w.p F.B a-1| ≤ F.ν
      exact abs_le.mpr (by constructor <;> linarith only [m,F.ν0,show w.p F.B a < 1 from wt_lt_one _])
  have r : w.r F.B a ≤ F.ν := G.cold H.R
  have p' := abs_le.mp p
  have r0 : 0 < w.r F.B a := wt_pos _
  have A : 0 < a := by linarith only [ha.1]
  rw [next_v,next_y,next_z]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,le_add_of_nonneg_right
    (mul_pos (F.S_pos ha) r0).le, add_le_add_right (mul_le_mul_of_nonneg_left r (F.S_pos ha).le) _⟩
  · nlinarith only [p'.2,r,F.ν0,A,ha.2]
  · nlinarith only [p'.1,r0,F.ν0,A,ha.2]
  · nlinarith only [p'.1,r,F.d0]
  · nlinarith only [p'.2,r0,F.d0,F.ν0]

noncomputable def lower (hot : Bool) := 28/100 + 16/100*level hot
noncomputable def upper (hot : Bool) := 40/100 + 17/100*level hot

structure Jump (F : Plan) (hot : Bool) (a : ℝ) (w u : State) : Prop where
  y : |u.y-(w.y+F.d*level hot-F.d)| ≤ 6*F.d*F.ν
  z : u.z ∈ Icc (w.z+F.S a/2) (w.z+2*F.S a)

lemma Ready.jump (H : Ready F hot a w) (G : Large F) (ha : a ∈ Range)
    (v : |w.v| ≤ F.d/10^4) (q : w.q F.B ∈ Icc (lower hot) (upper hot)) :
    High (F.next a w) ∧ Aim F false (lower hot) (upper hot) (w.q F.B)
      (F.next a (F.next a w)).v ∧ Jump F hot a w (F.next a (F.next a w)) := by
  obtain ⟨v',y',z'⟩ := H.move G ha
  have p := level_mem hot
  have s := (F.height ha w).2
  have drift := F.drift a w
  have lo := mul_le_mul_of_nonneg_right ha.1 p.1
  have hi := mul_le_mul_of_nonneg_right ha.2 p.1
  have ql := q.1
  have qu := q.2
  unfold lower at ql
  unfold upper at qu
  have k : High (F.next a w) := by
    refine ⟨⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [abs_le.mp v,abs_le.mp v',ql,hi,p,F.thin,F.ν_le]
    · linarith only [abs_le.mp v,abs_le.mp v',qu,lo,p,F.thin,F.ν_le]
    · linarith only [abs_le.mp H.y,drift.1,F.thin]
    · linarith only [abs_le.mp H.y,drift.2,F.thin]
    · linarith only [H.z,s,F.S_le ha]
  obtain ⟨v'',y'',z''⟩ := F.drop ha k
  refine ⟨k, ⟨fun e => ?_,fun e => ?_⟩, abs_le.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · unfold lower at e
    linarith only [abs_le.mp v,abs_le.mp v',abs_le.mp v'',e,ha.1,lo,F.thin,F.ν_le]
  · unfold upper at e
    linarith only [abs_le.mp v,abs_le.mp v',abs_le.mp v'',e,ha.2,hi,F.thin,F.ν_le]
  · linarith only [abs_le.mp y',abs_le.mp y'']
  · linarith only [abs_le.mp y',abs_le.mp y'']
  · linarith only [z'.1,z'']
  · linarith only [s,(F.height ha (F.next a w)).2]

lemma Stage.jump (A : Stage F t false l r) (G : Large F)
    (H : ∀ a ∈ Icc l r, Ready F hot a (F.orb t a)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t+2) false l' r' ∧
      ∀ a ∈ Icc l' r', Jump F hot a (F.orb t a) (F.orb (t+2) a) := by
  obtain ⟨x,y,s,C⟩ := A.cut G (lo := lower hot) (hi := upper hot)
    (by unfold lower; linarith only [F.thin,level_mem hot])
    (by unfold lower upper; linarith only [level_mem hot])
    (by unfold upper; linarith only [F.thin,level_mem hot])
  have e (a) (h : a ∈ Icc x y) : High (F.orb (t+1) a) ∧
      Aim F false (lower hot) (upper hot) (read F t false a) (F.orb (t+2) a).v ∧
      Jump F hot a (F.orb t a) (F.orb (t+2) a) := by
    rw [orb_succ (t := t+1),orb_succ]
    exact (H a (s h)).jump G (C.sub h) (A.v (s h)) (C.cross.inside a h)
  obtain ⟨l',r',m,D⟩ := C.advance (last := false) (m := t+2) (rev := false)
    (fun a h => (C.past a h).succ (F.high_live (C.sub h) (e a h).1)) (fun a h => (e a h).2.1)
    (by
      intro a h b k
      have M := C.q_move G (fun a h => (H _ (s h)).quiet (A.v (s h))) h k
      have U := M.fire G (C.sub h) (C.sub k) (e a h).1 (e b k).1 rfl
      rw [orb_succ (t := t+1), orb_succ (t := t+1)]
      exact U.grow (by linarith only [U.nonneg]) le_rfl)
  exact ⟨l',r',m.trans s,D,fun a h => (e a (m h)).2.2⟩

lemma Stage.lift (A : Stage F t false l r) (G : Large F)
    (H : ∀ a ∈ Icc l r, Ready F true a (F.orb t a)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t+1) false l' r' := by
  obtain ⟨x,y,s,C⟩ := A.cut G (lo := 1/10) (hi := 2/10)
    (by linarith only [F.thin]) (by norm_num) (by linarith only [F.thin])
  obtain ⟨l',r',m,D⟩ := C.advance (last := false) (rev := false) C.past
    (by
      intro a h
      have ha := C.sub h
      have v := abs_le.mp (A.v (s h))
      have v' := abs_le.mp ((H _ (s h)).move G ha).1
      change Aim F false _ _ ((F.orb t a).q F.B) (F.orb (t+1) a).v
      rw [orb_succ]
      change Aim F false _ _ _ (F.next a (F.orb t a)).v
      simp only [level, ↓reduceIte] at v'
      exact ⟨fun e => by linarith only [e,ha.1,v,v',F.thin,F.ν_le],
        fun e => by linarith only [e,ha.2,v,v',F.thin,F.ν_le]⟩)
    (by
      intro a h b k
      have M := C.q_move G (fun a h => (H _ (s h)).quiet (A.v (s h))) h k
      exact (M.mono (show _ ≤ |(F.orb t a).q F.B-(F.orb t b).q F.B|/100 by
        linarith only [M.nonneg])).grow (by linarith only [M.nonneg]) le_rfl)
  exact ⟨l',r',m.trans s,D⟩

end LongTails.Proofs.SeparableLogisticLargeRuns
