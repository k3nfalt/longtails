import LongTails.Proofs.SeparableLogisticNestedPair.SaturatedCharts
import LongTails.Proofs.SeparableLogisticNestedPair.PostBurnAddress

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open SeparableLogisticMixedPivots (lower Gate)
open SeparableLogisticPivotActions (read)
open SeparableLogisticMixedEpoch (Frame)
open ExpandedClock
open SeparableLogisticShiftedCalibration (gateLog)
open SeparableLogisticGuardedRun (guard)
noncomputable section
variable {K P J : ℕ} {w : Model K P J} {τ t : ℝ}

def signedGuard (h : Bool) (d z : ℝ) : Prop := if h then z≤ -d else d≤z

lemma visit_bounds (W : Windows w τ t) (X : Visit K P J) (good : post X) :
    |(w.visitChart X).p|≤6*w.b ∧ |(w.visitChart X).m|≤6*w.b := by
  cases X with
  | aux k s j p => exact ⟨(macro_guards W k s j p).1,(macro_guards W k s j p).2.1⟩
  | old x =>
    cases x with
    | start | burn => contradiction
    | hot k => exact ⟨(hot_room W k).1,(hot_room W k).2.1⟩
    | initial k => exact ⟨(coreChart_room W k .initial).1,(coreChart_room W k .initial).2.1⟩
    | third k => exact ⟨(coreChart_room W k .third).1,(coreChart_room W k .third).2.1⟩
    | pair k i p => exact ⟨(coreChart_room W k (.pair i p)).1,(coreChart_room W k (.pair i p)).2.1⟩

def corr (w : Model K P J) (v u : ℝ) (i : Fin 5) (z : Scores) :=
  FiveGram.slow v u i*avg z+FiveGram.tilt w.Kx w.h i/(1-w.Kx)*skew z

lemma score_chart (w : Model K P J) (f : Frame) (v u : ℝ) (n : Fin 5→ℝ) (z : Scores)
    (physical : (⟨FiveGram.meanRaw w.Kx v u n+FiveGram.fastRaw w.Kx w.h n,
       FiveGram.meanRaw w.Kx v u n-FiveGram.fastRaw w.Kx w.h n⟩ : Scores)=z) (i : Fin 5) :
    FiveGram.score f w.Kx v u w.h n i=(1-w.Kx*v^2)*FiveGram.coreReads f n i+w.corr v u i z := by
  rw [←physical];dsimp [corr,FiveGram.score,avg,skew];ring

lemma corr_bound (W : Windows w τ t) {v u : ℝ} (vn : |v|≤1) (un : |u|≤2)
    {z : Scores} (bound : |z.p|≤6*w.b ∧ |z.m|≤6*w.b) (i : Fin 3) :
    |w.corr v u (i.castLE (by decide)) z|≤18*w.b := by
  have D:=avg_skew bound.1 bound.2
  have hn:|w.h/(1-w.Kx)|≤1:=by
    rw [abs_div,abs_of_pos (by linarith only [W.ku] : 0<1-w.Kx),div_le_one (by linarith only [W.ku])]
    linarith only [W.hb,W.bk,W.ku]
  have m:=mul_le_mul vn D.1 (abs_nonneg _) zero_le_one
  have n:=mul_le_mul un D.1 (abs_nonneg _) (by norm_num : 0≤(2:ℝ))
  have l:=mul_le_mul hn D.2 (abs_nonneg _) zero_le_one
  fin_cases i
  · change |(-v)*avg z+0/(1-w.Kx)*skew z|≤_
    simp only [zero_div,zero_mul,add_zero,abs_mul,abs_neg];linarith only [m,W.bp]
  · change |(-v)*avg z+0/(1-w.Kx)*skew z|≤_
    simp only [zero_div,zero_mul,add_zero,abs_mul,abs_neg];linarith only [m,W.bp]
  · exact (abs_add_le ..).trans (by rw [abs_mul,abs_mul];change |u| * |avg z|+|w.h/(1-w.Kx)| * |skew z|≤_;linarith only [n,l])

lemma hidden_scores (w : Model K P J) (f : Frame) {v u : ℝ} (bv:w.b=w.Kx*v) (gv:w.g=w.Kx*u)
    (ku:w.Kx<1) (n : Fin 5→ℝ) :
    FiveGram.score f w.Kx v u w.h n 3=(w.hiddenScores n).p ∧
    FiveGram.score f w.Kx v u w.h n 4=(w.hiddenScores n).m := by
  rw [w.hidden_physical v u bv gv n]
  have nz:1-w.Kx≠0 := (sub_pos.mpr ku).ne'
  constructor
  · change _*0+1*FiveGram.meanRaw _ _ _ _+(1-w.Kx)/(1-w.Kx)*_=_
    rw [div_self nz];ring
  · change _*0+1*FiveGram.meanRaw _ _ _ _+(-(1-w.Kx))/(1-w.Kx)*_=_
    rw [neg_div,div_self nz];ring

lemma hidden_view (W : Windows w τ t) {e : ℝ} (small : e≤w.q*(w.b*lower w.δ P/8192))
    (initial : e≤w.b*lower w.δ P-t) (hot : e≤w.b)
    (N exc : ℤ) (X : Visit K P J) (good : post X) (p h : Bool)
    (tag : mark N exc X (if p then 3 else 4)=.sat h) :
    signedGuard h e (if p then (w.visitChart X).p else (w.visitChart X).m) := by
  cases X with
  | aux k s j side =>
    have gap:=small.trans (macro_guards W k s j side).2.2
    cases p <;> cases side <;> cases h <;> simp [mark] at tag <;> first | contradiction | exact gap
  | old x =>
    cases x with
    | start | burn => contradiction
    | hot k =>
      have z:=(hot_room W k).2.2
      cases p <;> cases h <;> simp [mark] at tag <;> first | contradiction | exact hot.trans z.1 | exact hot.trans z.2
    | initial k =>
      have z:=(coreChart_room W k .initial).2.2 (by simp)
      cases p <;> cases h <;> simp [mark] at tag <;> first | contradiction | exact initial.trans z.1 | exact initial.trans z.2
    | pair k j side =>
      have z:=(coreChart_room W k (.pair j side)).2.2 (by simp)
      cases p <;> cases h <;> simp [mark] at tag <;> first | contradiction | exact initial.trans z.1 | exact initial.trans z.2
    | third k => cases p <;> cases h <;> simp [mark] at tag

lemma oldSaturated {N exc : ℤ} (x : SeparableLogisticPivotClock.Tick K P) (i : Fin 3) {h : Bool}
    (tag : mark (J:=J) N exc (.old x) (i.castLE (by decide))=.sat h) :
    read N x i=.saturated h := by
  have m : mark (J:=J) N exc (.old x) (i.castLE (by decide))=.ofCore (read N x i) := by fin_cases i <;> rfl
  rw [m] at tag
  cases hx:read N x i with
  | half | pivot => rw [hx] at tag;contradiction
  | saturated b => rw [hx] at tag;cases tag;rfl

lemma aux_pivot {N : ℤ} (k:Fin K) (s:Fin (2*P)) (i:Fin 3) :
    read N (.pair k (rankRow s) (rankFirst s)) i=.saturated false ∨
      (read N (.pair k (rankRow s) (rankFirst s)) i=.pivot k (.pair (rankRow s) (rankFirst s)) ∧
       (i.castLE (by decide):Fin 5)≤1) := by
  cases he:rankFirst s <;> fin_cases i <;> simp [SeparableLogisticPivotActions.read]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model
