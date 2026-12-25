import LongTails.Proofs.SeparableLogisticLargeRuns.Macro

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

variable {F : Plan} {a b : ℝ} {w u : State}

variable {i j t : ℕ}

structure Progress (F : Plan) (i j : ℕ) (a : ℝ) (w : State) : Prop where
  y : w.y ∈ Icc (49*F.d/100+9*j*F.d^2/10) (51*F.d/100+101*j*F.d^2)
  cap : w.y ≤ 15*F.d/10+101*F.d^2
  z : w.z ∈ Icc (50*F.d) (700*F.d+(2+3*i+2*j*F.ν)*F.S a)

lemma Progress.start (h : Fresh F i a w) : Progress F i 0 a w := by
  refine ⟨by simpa using h.1,?_,by simpa using h.2⟩
  linarith only [h.1.2,F.d0,sq_nonneg F.d]

lemma Progress.next (h : Progress F i j a w) (e : w.y < 15*F.d/10) (g : Gain F a w u) :
    Progress F i (j+1) a u := by
  refine ⟨⟨?_,?_⟩,?_,h.z.1.trans g.z.1,?_⟩ <;> push_cast <;>
    linarith only [e,h.y.1,h.y.2,g.y.1,g.y.2,h.z.2,g.z.2]

lemma Progress.length (h : Progress F i j a w) : (j:ℝ)*F.d ≤ 2 := by
  apply le_of_mul_le_mul_right _ F.d0
  nlinarith only [h.y.1,h.cap,F.d0,F.thin]

lemma Progress.top (G : Large F) (ha : a ∈ Range) (h : Progress F i j a w) :
    w.z ≤ 700*F.d+(3+3*i)*F.S a := by
  have e := mul_le_mul_of_nonneg_left G.tiny (Nat.cast_nonneg j)
  have m : 2*(j:ℝ)*F.ν ≤ 1 := by linarith only [e,h.length]
  linarith only [h.z.2,mul_le_mul_of_nonneg_right m (F.S_pos ha).le]

lemma Progress.run (G : Large F) (hi : i < F.N) (ha : a ∈ Range) (h : Progress F i j a w) :
    Run F w := by
  have e := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ F.N by exact_mod_cast hi.le) (F.S_pos ha).le
  refine ⟨⟨?_,?_⟩,h.z.1,?_⟩
  · linarith only [h.y.1,F.d0, mul_nonneg (Nat.cast_nonneg j) (sq_nonneg F.d)]
  · nlinarith only [h.cap,F.d0,F.thin]
  · linarith only [h.top G ha,e,F.Z_le ha,F.thin,F.S_le ha]

lemma Progress.long (G : Large F) (h : Progress F i j a w) (e : 15*F.d/10 ≤ w.y) :
    F.P ≤ j := by
  suffices (F.P:ℝ) ≤ j by exact_mod_cast this
  apply F.P_le.trans
  apply le_of_mul_le_mul_right _ F.d0
  have b : 1/1000 ≤ (j:ℝ)*F.d := by
    apply le_of_mul_le_mul_right _ F.d0
    linarith only [e,h.y.2,F.d0]
  linarith only [G.scale,b]

lemma Progress.fresh (G : Large F) (ha : a ∈ Range) (h : Progress F i j a w)
    (e : 1496*F.d/1000 ≤ w.y) (g : Jump F false a w u) :
    Fresh F (i+1) a u := by
  have y := g.y
  simp only [level,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero] at y
  have m := mul_le_mul_of_nonneg_left F.ν_le F.d0.le
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [e,abs_le.mp y,m,F.d0]
  · nlinarith only [h.cap,abs_le.mp y,m,F.d0,F.thin]
  · linarith only [g.z.1,h.z.1,F.S_pos ha]
  · push_cast
    linarith only [g.z.2,h.top G ha]

lemma Block.advance (G : Large F) (hi : i < F.N) (B : Block F i t) :
    ∃ m, t+F.P ≤ m ∧ Block F (i+1) m := by
  by_contra none
  have path (j : ℕ) : ∃ l r, Stage F (t+2*j) false l r ∧
      ∀ a ∈ Icc l r, Progress F i j a (F.orb (t+2*j) a) := by
    induction j with
    | zero =>
      obtain ⟨l,r,A,H⟩ := B
      simp only [mul_zero,add_zero]
      exact ⟨l,r,A,fun a h => Progress.start (H a h)⟩
    | succ j ih =>
      obtain ⟨l,r,A,H⟩ := ih
      have run (a) (h : a ∈ Icc l r) := (H a h).run G hi (A.sub h)
      rw [Nat.mul_succ, ← Nat.add_assoc]
      by_cases stop : ∃ a ∈ Icc l r, 15*F.d/10 ≤ (F.orb (t+2*j) a).y
      · obtain ⟨a,h,k⟩ := stop
        have len := (H a h).long G k
        obtain ⟨x,y,s,C,T⟩ := A.jump G (fun a h => (run a h).ready (A.sub h) (A.v h))
        apply False.elim
        apply none
        refine ⟨t+2*j+2,by omega,x,y,C,fun b g =>
          (H b (s g)).fresh G (C.sub g) ?_ (T b g)⟩
        linarith only [k,abs_le.mp (A.variation h (s g))]
      · push Not at stop
        obtain ⟨x,y,s,C,T⟩ := A.pair G run
        exact ⟨x,y,C,fun a g => (H a (s g)).next (stop a (s g)) (T a g)⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (2/F.d)
  obtain ⟨l,r,A,H⟩ := path j
  exact (not_lt_of_ge (H l (left_mem_Icc.mpr A.cross.order)).length) ((div_lt_iff₀ F.d0).mp hj)

lemma alive (G : Large F) : ∃ t : ℕ, F.c*F.H/10^74 ≤ (t:ℝ) ∧ ∃ a ∈ Range, F.Past t a := by
  apply repeat_runs (Block F) (begin_blocks G) (fun _ h _ => Block.advance G h)
  rintro t ⟨l,r,A,_⟩
  have m := left_mem_Icc.mpr A.cross.order
  exact ⟨l,A.sub m,A.past _ m⟩

end LongTails.Proofs.SeparableLogisticLargeRuns
