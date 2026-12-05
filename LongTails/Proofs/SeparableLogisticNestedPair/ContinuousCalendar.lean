import LongTails.Proofs.SeparableLogisticNestedPair.ShootingBox

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

variable {X : Type*} [TopologicalSpace X]

def ContinuousScores (s : X→Scores) := Continuous (fun x=>(s x).p) ∧ Continuous (fun x=>(s x).m)

lemma shift_cont {b : X→ℝ} {s : X→Scores} (cb : Continuous b) (cs : ContinuousScores s) :
    ContinuousScores (fun x=>shift (b x) (s x)) := ⟨cs.1.add cb,cs.2.add cb⟩

lemma before_cont {q l : X→ℝ} {s : X→Scores} (cq : Continuous q) (cl : Continuous l) (cs : ContinuousScores s) :
    ContinuousScores (fun x=>beforeFirst (q x) (s x) (l x)) := ⟨cl,cs.2.add (cq.mul (cs.1.sub cl))⟩

lemma back_cont {q l r : X→ℝ} {s : X→Scores} (cq : Continuous q) (cl : Continuous l) (cr : Continuous r)
    (cs : ContinuousScores s) : ContinuousScores (fun x=>back (q x) (s x) (l x) (r x)) :=
  ⟨cl.add (cq.mul ((cs.2.add (cq.mul (cs.1.sub cl))).sub cr)),cr⟩

lemma walk_cont {q : X→ℝ} {s : X→Scores} {l r : X→ℕ→ℝ} (cq : Continuous q)
    (cs : ContinuousScores s) (cl : ∀j,Continuous (fun x=>l x j)) (cr : ∀j,Continuous (fun x=>r x j)) :
    ∀j,ContinuousScores (fun x=>walk (q x) (s x) (l x) (r x) j) := by
  intro j
  induction j with
  | zero => exact cs
  | succ j ih => exact back_cont cq (cl _) (cr _) ih

structure ContinuousModel {K P J : ℕ} (w : X→Model K P J) : Prop where
  kx : Continuous (fun x=>(w x).Kx)
  b : Continuous (fun x=>(w x).b)
  g : Continuous (fun x=>(w x).g)
  h : Continuous (fun x=>(w x).h)
  kp : ∀x,0<(w x).Kx
  ku : ∀x,(w x).Kx<1
  core : ∀k a,Continuous (fun x=>(w x).coreWeight k a)
  mid : ∀k,ContinuousScores (fun x=>(w x).gates.mid k)
  micro : ∀k s j plus,Continuous (fun x=>(w x).gates.smallRead k s j plus)

variable {K P J : ℕ} {w : X→Model K P J}

lemma ContinuousModel.q (cw : ContinuousModel w) : Continuous (fun x=>(w x).q) :=
  continuous_const.sub (continuous_const.mul cw.kx)

lemma block_targets (cw : ContinuousModel w) (k : Fin K) (s : Fin (2*P)) (i : ℕ) :
    Continuous (fun x=>((w x).block k s).left i) ∧ Continuous (fun x=>((w x).block k s).right i) := by
  by_cases h : i<J
  · simp only [Model.block,blockAt,dite_eq_left h]
    exact ⟨cw.micro ..,cw.micro ..⟩
  · simp only [Model.block,blockAt,dite_eq_right h]
    exact ⟨continuous_const,continuous_const⟩

lemma entry_cont (cw : ContinuousModel w) (k : Fin K) (s : Fin (2*P)) {out : X→Scores} (cs : ContinuousScores out) :
    ContinuousScores (fun x=>entered (w x).b ((w x).block k s) (out x)) := by
  by_cases z : s.val=0
  · simp only [Model.block,blockAt,ite_eq_left z,entered]
    exact shift_cont (cw.b.mul (cw.core k .initial)) (cw.mid k)
  · simp only [Model.block,blockAt,ite_eq_right z,entered]
    exact cs

lemma rewind_cont (cw : ContinuousModel w) (k : Fin K) (s : Fin (2*P)) {out : X→Scores} (cs : ContinuousScores out) (j : ℕ) :
    ContinuousScores (fun x=>rewind (w x).q (w x).b ((w x).block k s) (out x) j) := by
  apply walk_cont cw.q
  · exact shift_cont (cw.b.mul (cw.core k (.pair (ExpandedClock.rankRow s) (ExpandedClock.rankFirst s)))) (entry_cont cw k s cs)
  · exact fun i=>(block_targets cw k s i).1
  · exact fun i=>(block_targets cw k s i).2

lemma after_cont (cw : ContinuousModel w) : ∀i,ContinuousScores (fun x=>(w x).after i) := by
  intro i
  induction i with
  | zero => exact ⟨continuous_const,continuous_const⟩
  | succ i ih =>
    by_cases h : i/(2*P)<K ∧ i%(2*P)<2*P
    · simp only [Model.after,afterBlock,history,blocksAt,dite_eq_left h]
      apply rewind_cont cw ⟨_,h.1⟩ ⟨_,h.2⟩ ih
    · simp only [Model.after,afterBlock,history,blocksAt,dite_eq_right h]
      apply walk_cont cw.q
      · exact shift_cont (cw.b.mul continuous_const) ih
      · exact fun _=>continuous_const
      · exact fun _=>continuous_const

lemma track_cont (cw : ContinuousModel w) (k : Fin K) (s : Fin (2*P)) (j : ℕ) :
    ContinuousScores (fun x=>(w x).track k s j) :=
  rewind_cont cw k s (after_cont cw _) j

lemma middle_cont (cw : ContinuousModel w) (k : Fin K) :
    ContinuousScores (fun x=>(w x).middleMass k) := by
  have a := after_cont cw (k.val*(2*P))
  have mid := cw.mid k
  have pk (x:X) : 2*(w x).Kx≠0 := by positivity [cw.kp x]
  have pk' (x:X) : 2*(1-(w x).Kx)≠0 := by have := cw.ku x;positivity
  have avg' (y : X→Scores) (cy : ContinuousScores y) : Continuous (fun x=>avg (y x)) :=
    (cy.1.add cy.2).div_const _
  have skew' (y : X→Scores) (cy : ContinuousScores y) : Continuous (fun x=>skew (y x)) :=
    (cy.1.sub cy.2).div_const _
  have two : Continuous (fun _ : X=>(2:ℝ)) := continuous_const
  have ma := ((((avg' _ a).add (two.mul cw.b)).sub (cw.g.mul (cw.core k .third))).sub (avg' _ mid)).div (continuous_const.mul cw.kx) pk
  have di := (((skew' _ a).sub (cw.h.mul (cw.core k .third))).sub (skew' _ mid)).div (continuous_const.mul (continuous_const.sub cw.kx)) pk'
  exact ⟨ma.add di,ma.sub di⟩

lemma weight_cont (cw : ContinuousModel w) (p : Pivot K P J) : Continuous (fun x=>(w x).weight p) := by
  cases p with
  | core k a => exact cw.core k a
  | joint k plus => cases plus; exact (middle_cont cw k).2; exact (middle_cont cw k).1
  | aux k s j plus =>
    have cs := track_cont cw k s j
    have lr := block_targets cw k s j
    cases plus
    · exact (cs.2.add (cw.q.mul (cs.1.sub lr.1))).sub lr.2
    · exact cs.1.sub lr.1

lemma coreChart_cont (cw : ContinuousModel w) (k : Fin K) (a : SeparableLogisticMixedPivots.Gate P) :
    ContinuousScores (fun x=>(w x).coreChart k a) := by
  cases a with
  | third => exact cw.mid k
  | initial => exact shift_cont (cw.b.mul (cw.core k .initial)) (cw.mid k)
  | pair i fst => exact track_cont cw k (ExpandedClock.rank i fst) 0

lemma coef_cont (cw : ContinuousModel w) (N : ℤ) (b : ℕ) : ∀j i, Continuous (fun x=>(w x).coefficients N b j i) := by
  intro j
  induction j with
  | zero => exact fun _=>continuous_const
  | succ j ih =>
    intro i
    apply (ih i).add
    by_cases h : j<ExpandedClock.horizon b K P J
    · simp only [Model.calendarMark,dite_eq_left h]
      cases mark N (ModularRead.excess N (j-1)) (ExpandedClock.visitAt N b ⟨j,h⟩ : ExpandedClock.Visit K P J) i with
      | half => exact continuous_const
      | sat v => exact continuous_const
      | gate p => exact weight_cont cw p
    · simp only [Model.calendarMark,dite_eq_right h];exact continuous_const

end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
