import LongTails.Proofs.SeparableLogisticNestedPair.PostBurnGuard

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticPivotClock (length)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticShiftedCalibration (gateLog)
open SeparableLogisticShiftedScale (frame)
open ExpandedClock

noncomputable section
variable {K P J : ℕ} {w : Model K P J} {N : ℤ} {b : ℕ} {t τ v u D e m : ℝ}

private lemma auxCore (N e : ℤ) (k : Fin K) (r : Fin (2*P)) (j : Fin J) (p : Bool) (i : Fin 3) :
    mark N e (.aux k r j p) (i.castLE (by decide))=.sat false := by fin_cases i <;> rfl

private lemma pairCorr (w : Model K P J) (v u : ℝ) (a : Fin 3) (ai : (a.castLE (by decide) : Fin 5) ≤1) (z : Scores) :
    w.corr v u (a.castLE (by decide)) z= -(v*avg z) := by
  fin_cases a
  · change (-v)*_+0/(1-w.Kx)*_= _;ring
  · change (-v)*_+0/(1-w.Kx)*_= _;ring
  · norm_num at ai

lemma saturated_post (W : Windows w τ t) (bv:w.b=w.Kx*v) (gv:w.g=w.Kx*u)
    (vn : |v|≤1) (un : |u|≤2) (factor : 1/2≤1-w.Kx*v^2)
    (margin : e+18*w.b≤D/2) (D0:0≤D)
    (gap : e+t≤w.b*(w.b*lower w.δ P/8192))
    (small : e≤w.q*(w.b*lower w.δ P/8192))
    (initial : e≤w.b*lower w.δ P-t) (hot : e≤w.b)
    (base : ∀(k:Fin K) (s:Fin (2*P)), -t≤(1-w.Kx*v^2)*gateLog (w.gates.source.inputs k) (.pair (rankRow s) (rankFirst s))-
      v*avg (w.track k s 0))
    {out : SeparableLogisticMixedEpoch.State}
    (run:SeparableLogisticGuardedRun.Run w.gates.source w.δ w.r w.a m D (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (Ppos : 0<P) (launch : w.atTime N b (b+1)=w.after (K*(2*P)))
    (s:Fin (horizon b K P J)) (late : b<s.val) (i:Fin 5) (h:Bool)
    (marking:w.calendarMark N b s i=.sat h) :
    signedGuard h e (FiveGram.score (frame w.δ w.r w.gates.source.β w.gates.source.κ)
      w.Kx v u w.h (w.coefficients N b s) i) := by
  let f:=frame w.δ w.r w.gates.source.β w.gates.source.κ
  let n:=w.coefficients N b s
  let X:=visitAt N b s
  let z:=w.visitChart X
  have ku:w.Kx<1:=by linarith only [W.ku]
  have phys:=physical_visit w N b Ppos W.kp ku v u bv gv launch s late
  have H:mark N (ModularRead.excess N (s.val-1)) X i=.sat h:=by
    simpa only [calendarMark,dite_eq_left s.isLt] using marking
  have post:=post_action N b s late
  change ExpandedClock.post X ∧ _ at post
  change signedGuard h e (FiveGram.score f w.Kx v u w.h n i)
  by_cases first:i.val<3
  · let a:Fin 3:=⟨i.val,first⟩
    have eq:i=a.castLE (by decide):=Fin.ext rfl
    have g:=projected_guard w run s a
    rw [post.2] at g
    rw [eq] at H ⊢
    rw [score_chart w f v u n z phys _]
    have c:=corr_bound W vn un (visit_bounds W X post.1) a
    have paid (hh:Bool) (act:SeparableLogisticPivotActions.read N (underneath X) a=.saturated hh) :
        signedGuard hh e ((1-w.Kx*v^2)*FiveGram.coreReads f n (a.castLE (by decide))+w.corr v u (a.castLE (by decide)) z) := by
      rw [act] at g
      have cc:=abs_le.mp c
      change -_≤w.corr v u (a.castLE (by decide)) z ∧ _ at cc
      have fp:0≤1-w.Kx*v^2:=by linarith
      cases hh
      · change D≤FiveGram.coreReads f n (a.castLE (by decide)) at g
        change e≤_
        nlinarith only [mul_le_mul_of_nonneg_left g fp,mul_le_mul_of_nonneg_right factor D0,margin,cc.1]
      · change FiveGram.coreReads f n (a.castLE (by decide))≤ -D at g
        change _≤ -e
        nlinarith only [mul_le_mul_of_nonneg_left g fp,mul_le_mul_of_nonneg_right factor D0,margin,cc.2]
    cases xv:X with
    | old y => exact paid _ (by rw [xv];exact oldSaturated y a (xv ▸ H))
    | aux k r j side =>
      have cold : h=false := by rw [xv,auxCore] at H;exact (Mark.sat.inj H).symm
      subst h
      obtain ca|⟨ca,ai⟩:=aux_pivot (N:=N) k r a
      · exact paid false (by rw [xv];exact ca)
      · have ca':SeparableLogisticPivotActions.read N (underneath X) a=.pivot k (.pair (rankRow r) (rankFirst r)):=by rw [xv];exact ca
        rw [ca'] at g
        change FiveGram.coreReads f n (a.castLE (by decide))=gateLog (w.gates.source.inputs k) _ at g
        have re:w.corr v u (a.castLE (by decide)) z= -(v*avg (w.macroChart k r j side)) := by
          have zs:z=w.macroChart k r j side:=congrArg w.visitChart xv
          rw [zs]
          exact pairCorr w v u a ai _
        change e≤_
        rw [g,re]
        linarith only [base k r,macro_lift W k r j side v bv,gap]
  · have ids : i=3 ∨ i=4 := by
      have := i.isLt
      rcases (by omega : i.val=3 ∨ i.val=4) with h3|h4
      · exact Or.inl (Fin.ext h3)
      · exact Or.inr (Fin.ext h4)
    have pair:=hidden_scores w f bv gv ku n
    have val:w.hiddenScores n=z:=w.visit_trajectory N b Ppos W.kp ku launch s late
    rcases ids with rfl|rfl
    · rw [pair.1,val]
      exact hidden_view W small initial hot N _ X post.1 true h H
    · rw [pair.2,val]
      exact hidden_view W small initial hot N _ X post.1 false h H

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model
