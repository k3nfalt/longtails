import LongTails.Proofs.SeparableLogisticLargeRuns.Moves

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

variable {F : Plan} {a b : ℝ} {w u : State}

variable {l r : ℝ} {t : ℕ}

structure Run (F : Plan) (w : State) : Prop where
  y : w.y ∈ Icc (4*F.d/10) (16*F.d/10)
  z : w.z ∈ Icc (50*F.d) (1/1000)

lemma Run.ready (H : Run F w) (ha : a ∈ Range) (v : |w.v| ≤ F.d/10^4) : Ready F false a w := by
  have t : |a*w.v| ≤ F.d/10^4 := by
    rw [abs_mul,abs_of_pos (show 0 < a by linarith only [ha.1])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha.2])).trans v
  refine ⟨abs_le.mpr ⟨?_,?_⟩,H.z.2,?_,?_⟩
  all_goals
    try simp only [State.u,State.x,Bool.false_eq_true,↓reduceIte]
    linarith only [H.y.1,H.y.2,abs_le.mp t,H.z.1,F.d0]

structure Half (F : Plan) (w : State) : Prop where
  v : w.v ∈ Icc (2*F.d) (11*F.d)
  y : w.y ≤ 2*F.d
  z : 50*F.d ≤ w.z

lemma Half.quiet (H : Half F w) (ha : a ∈ Range) :
    |w.v| ≤ 1 ∧ F.d/10^4 ≤ w.u a ∧ F.d/10^4 ≤ w.v := by
  unfold State.u
  have e := mul_le_mul ha.2 H.v.2 (by linarith only [H.v.1,F.d0]) (by norm_num)
  refine ⟨abs_le.mpr ⟨?_,?_⟩, ?_, ?_⟩ <;>
    linarith only [H.v.1,H.v.2,H.y,H.z,e,F.thin,F.d0]

lemma Run.first (H : Run F w) (G : Large F) (ha : a ∈ Range) (v : |w.v| ≤ F.d/10^4)
    (q : w.q F.B ∈ Icc F.d (100*F.d)) :
    Aim F true F.d (100*F.d) (w.q F.B) ((F.next a w).x a) ∧
      (|(F.next a w).x a| ≤ F.d/10^4 → Half F (F.next a w)) := by
  obtain ⟨v',y',z'⟩ := (H.ready ha v).move G ha
  simp only [level,Bool.false_eq_true,↓reduceIte,mul_zero,sub_zero,add_zero] at v' y'
  have δ := mul_le_mul_of_nonneg_left F.ν_le F.d0.le
  have y0 : 39*F.d/100 ≤ (F.next a w).y := by linarith only [H.y.1,abs_le.mp y',δ,F.d0]
  have y1 : (F.next a w).y ≤ 161*F.d/100 := by linarith only [H.y.2,abs_le.mp y',δ,F.d0]
  have pos : 0 ≤ (F.next a w).v := by linarith only [q.1,abs_le.mp v,abs_le.mp v',G.tiny,F.d0]
  have lo := mul_le_mul_of_nonneg_right ha.1 pos
  have hi := mul_le_mul_of_nonneg_right ha.2 pos
  unfold State.x
  refine ⟨⟨fun e => ?_,fun e => ?_⟩,fun x => ⟨⟨?_,?_⟩,?_,H.z.1.trans z'.1⟩⟩
  · linarith only [e,hi,y0,abs_le.mp v,abs_le.mp v',G.tiny,F.d0]
  · linarith only [e,lo,y1,abs_le.mp v,abs_le.mp v',G.tiny,F.d0]
  · linarith only [hi,y0,abs_le.mp x,F.d0]
  · linarith only [lo,y1,abs_le.mp x,F.d0]
  · linarith only [y1,F.d0]

lemma Half.second (H : Half F w) (G : Large F) (ha : a ∈ Range)
    (p : w.p F.B a ∈ Icc F.d (100*F.d)) :
    Aim F true F.d (100*F.d) (w.p F.B a) (F.next a w).v ∧
    (F.next a w).y ∈ Icc (w.y+99*F.d^2/100) (w.y+100*F.d^2) ∧
    (F.next a w).z ∈ Icc w.z (w.z+F.S a*F.ν) := by
  obtain ⟨_,u,v⟩ := H.quiet ha
  have q : w.q F.B ≤ F.ν := G.cold v
  have r : w.r F.B a ≤ F.ν := G.cold u
  have q0 : 0 < w.q F.B := wt_pos _
  have r0 : 0 < w.r F.B a := wt_pos _
  have ap := mul_le_mul_of_nonneg_right ha.1 (add_pos (show 0 < w.p F.B a from wt_pos _) r0).le
  have aq := mul_le_mul_of_nonneg_right ha.2 (add_pos (show 0 < w.p F.B a from wt_pos _) r0).le
  rw [next_v,next_y,next_z]
  refine ⟨⟨fun e => ?_,fun e => ?_⟩,⟨?_,?_⟩, le_add_of_nonneg_right (mul_pos (F.S_pos ha) r0).le,
    add_le_add_right (mul_le_mul_of_nonneg_left r (F.S_pos ha).le) _⟩
  · linarith only [e,aq,r,G.tiny,H.v.1,q0,F.d0]
  · linarith only [e,ap,r0,G.tiny,H.v.2,q,F.d0]
  · nlinarith only [p.1,r,G.tiny,F.d0]
  · nlinarith only [p.2,r0,F.d0]

structure Gain (F : Plan) (a : ℝ) (w u : State) : Prop where
  y : u.y ∈ Icc (w.y+9*F.d^2/10) (w.y+101*F.d^2)
  z : u.z ∈ Icc w.z (w.z+2*F.S a*F.ν)

lemma Stage.pair (A : Stage F t false l r) (G : Large F)
    (H : ∀ a ∈ Icc l r, Run F (F.orb t a)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t+2) false l' r' ∧
      ∀ a ∈ Icc l' r', Gain F a (F.orb t a) (F.orb (t+2) a) := by
  have lo : F.d/100 ≤ F.d := by linarith only [F.d0]
  have hi : F.d ≤ 100*F.d := by linarith only [F.d0]
  have top : 100*F.d ≤ 1-F.d/100 := by linarith only [F.thin]
  obtain ⟨x,y,s,C⟩ := A.cut G lo hi top
  have left (a) (h : a ∈ Icc x y) := (H a (s h)).first G (C.sub h) (A.v (s h)) (C.cross.inside a h)
  have move (a) (h : a ∈ Icc x y) := ((H a (s h)).ready (C.sub h) (A.v (s h))).move G (C.sub h)
  have quiet (a) (h : a ∈ Icc x y) := ((H a (s h)).ready (C.sub h) (A.v (s h))).quiet (A.v (s h))
  obtain ⟨u,v,m,D⟩ := C.advance (last := true) (rev := true) C.past
    (fun a h => by rw [orb_succ (t := t)]; exact (left a h).1)
    (by
      intro a h b k
      have M := C.q_move G quiet h k
      have V : |(F.orb (t+1) b).v| ≤ 1 := by
        have e := (move b k).1
        simp only [level,Bool.false_eq_true,↓reduceIte,mul_zero,sub_zero] at e
        have q : (F.orb t b).q F.B ∈ Icc F.d (100*F.d) := C.cross.inside b k
        rw [F.orb_succ]
        change |(F.next b (F.orb t b)).v| ≤ 1
        exact abs_le.mpr (by constructor <;>
          linarith only [abs_le.mp e,q.1,q.2,abs_le.mp (A.v (s k)),F.thin,F.ν_le,F.d0])
      exact (M.mono (show _ ≤ |(F.orb t a).q F.B-(F.orb t b).q F.B|/100 by
        linarith only [M.nonneg])).grow_x (C.sub h) V rfl)
  have half (a) (h : a ∈ Icc u v) : Half F (F.orb (t+1) a) := by
    have e : |(F.orb (t+1) a).x a| ≤ F.d/10^4 := abs_le.mpr (D.cross.inside a h)
    rw [F.orb_succ] at e ⊢
    exact (left a (m h)).2 e
  obtain ⟨i,j,g,E⟩ := D.cut G lo hi top
  have right (a) (h : a ∈ Icc i j) := (half a (g h)).second G (E.sub h) (E.cross.inside a h)
  obtain ⟨l',r',z,J⟩ := E.advance (last := false) (rev := true) E.past
    (fun a h => by rw [orb_succ (t := t+1)]; exact (right a h).1)
    (fun _ h _ k => E.p_move G (fun a h => (half a (g h)).quiet (E.sub h)) h k)
  refine ⟨l',r',z.trans (g.trans (m.trans s)),J,fun a h => ?_⟩
  obtain ⟨_,dy,dz⟩ := move a (m (g (z h)))
  obtain ⟨_,y2,z2⟩ := right a (z h)
  rw [show F.next a (F.orb t a) = F.orb (t+1) a from (F.orb_succ t a).symm] at dy dz
  simp only [level,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero] at dy
  have tiny := mul_le_mul_of_nonneg_left G.tiny F.d0.le
  rw [orb_succ (t := t+1)]
  change Gain F a _ (F.next a (F.orb (t+1) a))
  exact ⟨⟨by linarith only [abs_le.mp dy,y2.1,tiny,sq_nonneg F.d],
    by linarith only [abs_le.mp dy,y2.2,tiny,sq_nonneg F.d]⟩, dz.1.trans z2.1,
    by linarith only [dz.2,z2.2]⟩

end LongTails.Proofs.SeparableLogisticLargeRuns
