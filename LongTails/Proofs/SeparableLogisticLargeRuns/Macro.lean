import LongTails.Proofs.SeparableLogisticLargeRuns.Cycle

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

variable {F : Plan} {a b : ℝ} {w u : State}

variable {l r : ℝ} {t j : ℕ}

lemma warm (ha : a ∈ Range) (v : |w.v| ≤ F.d/10^4)
    (y : w.y ∈ Icc (-16*F.d/10) (-4*F.d/10)) (z : w.z ∈ Icc 0 (1/1000)) :
    Ready F true a w := by
  have av : |a*w.v| ≤ F.d/10^4 := by
    rw [abs_mul,abs_of_pos (show 0 < a by linarith only [ha.1])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha.2])).trans v
  refine ⟨abs_le.mpr ⟨?_,?_⟩,z.2,?_,?_⟩
  all_goals
    try simp only [State.u,State.x,↓reduceIte]
    linarith only [abs_le.mp av,y.1,y.2,z.1,F.d0]

structure Prep (F : Plan) (j : ℕ) (a : ℝ) (w : State) : Prop where
  y : |w.y+3*F.d/2| ≤ (3+6*j)*F.d*F.ν
  z : w.z ∈ Icc (j*F.S a/2) ((2+2*j)*F.S a)

lemma Prep.bounds (G : Large F) (ha : a ∈ Range) (h : Prep F j a w)
    (e : (j:ℝ) ≤ 11*F.c*F.d) :
    |w.y+3*F.d/2| ≤ F.d/1000 ∧ w.z ∈ Icc 0 (700*F.d) := by
  have S := F.S_pos ha
  have c : 1 ≤ F.c := by linarith only [F.high,F.big]
  have m : (j:ℝ) ≤ 11*F.c := by nlinarith only [e,F.thin,F.c0]
  have err : (3+6*(j:ℝ))*F.ν ≤ 1/1000 := by
    linarith only [mul_le_mul_of_nonneg_right (show 3+6*(j:ℝ) ≤ 69*F.c by linarith only [m,c]) F.ν0.le,
      G.error]
  refine ⟨h.y.trans ?_, le_trans (by positivity) h.z.1, h.z.2.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right err F.d0.le]
  · have hi : 2+2*(j:ℝ) ≤ 23*F.c*F.d := by linarith only [e,F.wide]
    apply (mul_le_mul_of_nonneg_right hi S.le).trans
    have r := (le_div_iff₀ F.c0).mp (F.S_mem ha).2
    linarith only [mul_le_mul_of_nonneg_left r F.d0.le,F.d0]

lemma prepare (G : Large F) (j : ℕ) (e : (j:ℝ) ≤ 11*F.c*F.d) :
    ∃ t l r, Stage F t false l r ∧ ∀ a ∈ Icc l r, Prep F j a (F.orb t a) := by
  induction j with
  | zero =>
    obtain ⟨l,r,A⟩ := Stage.start G
    refine ⟨2,l,r,A,fun a h => ?_⟩
    obtain ⟨_,_,y,z⟩ := F.start (A.sub h)
    exact ⟨by simpa using y,by simpa using z⟩
  | succ j ih =>
    push_cast at e
    have j0 : (j:ℝ) ≤ 11*F.c*F.d := by linarith
    obtain ⟨t,l,r,A,B⟩ := ih j0
    have ready (a) (h : a ∈ Icc l r) : Ready F true a (F.orb t a) := by
      obtain ⟨y,z⟩ := Prep.bounds G (A.sub h) (B a h) j0
      exact warm (A.sub h) (A.v h) (by constructor <;> linarith only [abs_le.mp y,F.d0])
        ⟨z.1,by linarith only [z.2,F.thin]⟩
    obtain ⟨x,y,s,C,D⟩ := A.jump G ready
    refine ⟨t+2,x,y,C,fun a h => ?_⟩
    obtain ⟨y0,z0⟩ := B a (s h)
    obtain ⟨y1,z1⟩ := D a h
    simp only [level,↓reduceIte,mul_one,add_sub_cancel_right] at y1
    refine ⟨abs_le.mpr ⟨?_,?_⟩, ?_, ?_⟩ <;> push_cast <;>
      linarith only [abs_le.mp y0,abs_le.mp y1,z0.1,z0.2,z1.1,z1.2]

def Fresh (F : Plan) (i : ℕ) (a : ℝ) (w : State) :=
  w.y ∈ Icc (49*F.d/100) (51*F.d/100) ∧
    w.z ∈ Icc (50*F.d) (700*F.d+(2+3*i)*F.S a)

def Block (F : Plan) (i t : ℕ) :=
  ∃ l r, Stage F t false l r ∧ ∀ a ∈ Icc l r, Fresh F i a (F.orb t a)

lemma begin_blocks (G : Large F) : ∃ t, Block F 0 t := by
  let m := ⌈10*F.c*F.d⌉₊
  have m0 : 10*F.c*F.d ≤ (m:ℝ) := Nat.le_ceil _
  have m1 : (m:ℝ) ≤ 11*F.c*F.d := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ 10*F.c*F.d from
      mul_nonneg (mul_nonneg (by norm_num) F.c0.le) F.d0.le)
    unfold m
    linarith only [c,F.wide]
  obtain ⟨t,l,r,A,H⟩ := prepare G m m1
  have vals (a) (h : a ∈ Icc l r) := Prep.bounds G (A.sub h) (H a h) m1
  have ready (a) (h : a ∈ Icc l r) : Ready F true a (F.orb t a) := by
    have e := vals a h
    exact warm (A.sub h) (A.v h) (by constructor <;> linarith only [abs_le.mp e.1,F.d0])
      ⟨e.2.1,by linarith only [e.2.2,F.thin]⟩
  obtain ⟨x,y,s,C⟩ := A.lift G ready
  have gain {a : ℝ} {w : State} (ha : a ∈ Range) (k : Ready F true a w) :
      |(F.next a w).y-(w.y+F.d)| ≤ F.d/1000 := by
    have e := (k.move G ha).2.1
    simp only [level,↓reduceIte,mul_one] at e
    exact e.trans (by linarith only [mul_le_mul_of_nonneg_left F.ν_le F.d0.le,F.d0])
  have next (a) (h : a ∈ Icc x y) : Ready F true a (F.orb (t+1) a) := by
    have ha := C.sub h
    have e := vals a (s h)
    have y0 := gain ha (ready a (s h))
    have z0 := F.height ha (F.orb t a)
    apply warm ha (C.v h)
    · rw [orb_succ]
      change (F.next a (F.orb t a)).y ∈ _
      constructor <;> linarith only [abs_le.mp y0,abs_le.mp e.1,F.d0]
    · rw [orb_succ]
      exact ⟨e.2.1.trans z0.1,z0.2.trans (by linarith only [e.2.2,F.S_le ha,F.thin])⟩
  obtain ⟨u,v,z,D⟩ := C.lift G next
  refine ⟨t+2,u,v,D,fun a h => ?_⟩
  have ha := D.sub h
  have e := vals a (s (z h))
  have y0 := gain ha (ready a (s (z h)))
  have y1 := gain ha (next a (z h))
  have z0 := F.height ha (F.orb t a)
  have z1 := F.height ha (F.orb (t+1) a)
  have lb : 50*F.d ≤ (F.orb t a).z := by
    apply le_trans _ (H a (s (z h))).z.1
    have p := (div_le_iff₀ F.c0).mp (F.S_mem ha).1
    linarith only [mul_le_mul_of_nonneg_right p F.d0.le, mul_le_mul_of_nonneg_right m0 (F.S_pos ha).le]
  have e1 : F.next a (F.orb t a) = F.orb (t+1) a := (F.orb_succ t a).symm
  have e2 : F.next a (F.orb (t+1) a) = F.orb (t+2) a := (F.orb_succ (t+1) a).symm
  rw [e1] at y0 z0
  rw [e2] at y1 z1
  refine ⟨⟨?_,?_⟩,lb.trans (z0.1.trans z1.1),?_⟩
  · linarith only [abs_le.mp e.1,abs_le.mp y0,abs_le.mp y1,F.d0]
  · linarith only [abs_le.mp e.1,abs_le.mp y0,abs_le.mp y1,F.d0]
  · push_cast
    linarith only [z0.2,z1.2,e.2.2]

end LongTails.Proofs.SeparableLogisticLargeRuns
