import LongTails.Proofs.SeparableLogisticNestedPair.CalendarSize
import LongTails.Proofs.SeparableLogisticNestedPair.ScheduleCoverage
namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}
open SeparableLogisticMixedBurn (Good terminal)
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticMixedEpoch (Frame)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticShiftedCalibration (gateLog)
open SeparableLogisticPivotClock (location slot length)
open ExpandedClock
variable {K P : ℕ} {τ δ r c B : ℝ} {N : ℤ} {burn : ℕ}
noncomputable section

structure Aligned (x : Controls K P τ c Q) (δ r B : ℝ) (N : ℤ) (burn : ℕ) : Prop where
  S : Scales δ r N c τ Q P K
  launch_eq : LaunchMatches x δ r B N burn
  integers : 100000≤N
  odd : Odd N
  end' : terminal N (Startup.integerState N burn)
  live : ∀j<burn,Good N (Startup.integerState N j) ∧ ¬terminal N (Startup.integerState N j)
  kp : 0<K
  pp : 0<P

structure Prepared (x : Controls K P τ c Q) (δ r B : ℝ) (N : ℤ) (burn : ℕ) : Prop where
  S : Scales δ r N c τ Q P K
  matched : Matches x δ r B N burn
  integers : 100000≤N
  odd : Odd N
  end' : terminal N (Startup.integerState N burn)
  live : ∀j<burn,Good N (Startup.integerState N j) ∧ ¬terminal N (Startup.integerState N j)
  kp : 0<K
  pp : 0<P

variable {x : Controls K P τ c Q}

lemma Prepared.aligned (D : Prepared x δ r B N burn) : Aligned x δ r B N burn :=
  ⟨D.S,D.matched.launch,D.integers,D.odd,D.end',D.live,D.kp,D.pp⟩

lemma Aligned.run (D : Aligned x δ r B N burn) :
    let w:=physical δ r N c x
    let m:=lower δ P
    SeparableLogisticGuardedRun.Run w.gates.source δ r ((N:ℝ)/2) m (2*(m/8))
      (stream N burn) 0 (length burn K P) ⟨0,0,0⟩ (w.gates.source.state δ r ((N:ℝ)/2) 0) := by
  intro w m
  have a:=SeparableLogisticGuardedPath.complete_of_start D.integers D.end' D.live D.S.core D.S.time D.kp (gates x).source
    (gateFit x D.S.time.noise.le).core (start_core_of_launch D.S D.launch_eq)
  exact a


lemma Prepared.run (D : Prepared x δ r B N burn) :
    let w:=physical δ r N c x
    let m:=lower δ P
    SeparableLogisticGuardedRun.Run w.gates.source δ r ((N:ℝ)/2) m (2*(m/8))
      (stream N burn) 0 (length burn K P) ⟨0,0,0⟩ (w.gates.source.state δ r ((N:ℝ)/2) 0) := D.aligned.run

lemma Aligned.enter (D : Aligned x δ r B N burn) :
    let w:=physical δ r N c x
    w.atTime N burn (burn+1)=w.after (K*(2*P)) := by
  intro w
  have eq:=entrance_of_launch x D.S D.launch_eq (by linarith only [D.integers]) D.odd D.live D.end'
  rw [Model.atTime,Model.hidden_physical w (slope N x) (helper N x) rfl rfl]
  cases h:w.after (K*(2*P))
  have p:=eq.1
  have m:=eq.2
  change _=(w.after (K*(2*P))).p at p
  change _=(w.after (K*(2*P))).m at m
  rw [h] at p m
  congr 1


lemma Prepared.enter (D : Prepared x δ r B N burn) :
    let w:=physical δ r N c x
    w.atTime N burn (burn+1)=w.after (K*(2*P)) := D.aligned.enter

lemma Aligned.cert (D : Aligned x δ r B N burn) :
    SeparableLogisticShiftedScores.Cert (projected δ r x) N δ (((1-δ)^2)^P) :=
  SeparableLogisticGuardedJunction.cert_of_start D.integers D.kp D.S.core D.S.time
    (gateFit x D.S.time.noise.le).core (start_core_of_launch D.S D.launch_eq)


lemma Prepared.cert (D : Prepared x δ r B N burn) :
    SeparableLogisticShiftedScores.Cert (projected δ r x) N δ (((1-δ)^2)^P) := D.aligned.cert

lemma old_gate (N : ℤ) (burn : ℕ) (k : Fin K) (a : Gate P) :
    stream N burn ((slot burn (k,a)).1:ℕ) (location a).2=SeparableLogisticNominalScores.Action.pivot k a := by
  change stream N burn (SeparableLogisticPivotClock.offset burn P k+(location a).1) _=_
  rw [SeparableLogisticClockAddress.at_block N k _ (SeparableLogisticPivotClock.location_lt a)]
  cases a with
  | initial => rw [show (location (P:=P) .initial).1=2*P from rfl,SeparableLogisticPivotClock.initial_at];rfl
  | third => rw [show (location (P:=P) .third).1=2*P+1 from rfl,SeparableLogisticPivotClock.third_at];rfl
  | pair i fst => rw [SeparableLogisticPivotClock.pair_at];cases fst <;> rfl

lemma Aligned.projected_gate (D : Aligned x δ r B N burn) (k : Fin K) (a : Gate P) :
    let w:=physical δ r N c x
    FiveGram.coreReads (projected δ r x) (w.coefficients N burn (gateDate (sweepLength c) burn k a))
      ((location a).2.castLE (by decide))=gateLog ((gates x).source.inputs k) a := by
  intro w
  have g:=Model.projected_guard w D.run (gateDate (sweepLength c) burn k a) (location a).2
  rw [compress_gateDate,old_gate] at g
  exact g


lemma Prepared.projected_gate (D : Prepared x δ r B N burn) (k : Fin K) (a : Gate P) :
    let w:=physical δ r N c x
    FiveGram.coreReads (projected δ r x) (w.coefficients N burn (gateDate (sweepLength c) burn k a))
      ((location a).2.castLE (by decide))=gateLog ((gates x).source.inputs k) a := D.aligned.projected_gate k a

lemma Aligned.hidden_gate (D : Aligned x δ r B N burn) (k : Fin K) (a : Gate P) :
    let w:=physical δ r N c x
    let n:=w.coefficients N burn (gateDate (sweepLength c) burn k a)
    let Y:=FiveGram.meanRaw w.Kx (slope N x) (helper N x) n
    let F:=FiveGram.fastRaw w.Kx w.h n
    Y=avg (w.coreChart k a) ∧ F=skew (w.coreChart k a) := by
  intro w n Y F
  have W:=tuned D.S x
  have tr:=w.core_trajectory N burn D.pp W.kp (W.ku.trans_lt (by norm_num)) D.enter k a
  change w.hiddenScores n=w.coreChart k a at tr
  rw [Model.hidden_physical w (slope N x) (helper N x) rfl rfl] at tr
  have a:=congrArg Scores.p tr
  have b:=congrArg Scores.m tr
  change Y+F=_ at a
  change Y-F=_ at b
  dsimp only [avg,skew];constructor <;> linarith only [a,b]


lemma Prepared.hidden_gate (D : Prepared x δ r B N burn) (k : Fin K) (a : Gate P) :
    let w:=physical δ r N c x
    let n:=w.coefficients N burn (gateDate (sweepLength c) burn k a)
    let Y:=FiveGram.meanRaw w.Kx (slope N x) (helper N x) n
    let F:=FiveGram.fastRaw w.Kx w.h n
    Y=avg (w.coreChart k a) ∧ F=skew (w.coreChart k a) := D.aligned.hidden_gate k a

lemma physical_hidden (w : Model K P (sweepLength c)) (f : Frame) (v u : ℝ)
    (bv : w.b=w.Kx*v) (gv : w.g=w.Kx*u) (ku : w.Kx<1) (n : Fin 5→ℝ) (plus : Bool) :
    FiveGram.score f w.Kx v u w.h n (if plus then 3 else 4)=
      (if plus then (w.hiddenScores n).p else (w.hiddenScores n).m) := by
  rw [w.hidden_physical v u bv gv]
  have k1 := (sub_pos.mpr ku).ne'
  cases plus <;> simp [FiveGram.score,FiveGram.coreReads,FiveGram.slow,FiveGram.tilt,k1]
  field_simp [k1]
  ring

lemma Aligned.raw_pivot (D : Aligned x δ r B N burn) (p : Pivot K P (sweepLength c)) :
    let w:=physical δ r N c x
    let idx:=sourceAddress burn p
    readout δ r N c x (w.coefficients N burn idx.1) idx.2=prescribed δ r c N x p := by
  intro w
  have win:=tuned D.S x
  have ku:w.Kx<1:=win.ku.trans_lt (by norm_num)
  have k0:w.Kx≠0:=win.kp.ne'
  cases p with
  | core k a =>
    dsimp only [sourceAddress,prescribed]
    have g:=D.projected_gate k a
    have ⟨Y,F⟩:=D.hidden_gate k a
    let n:=w.coefficients N burn (gateDate (sweepLength c) burn k a)
    change FiveGram.coreReads (projected δ r x) n _=_ at g
    change FiveGram.meanRaw w.Kx (slope N x) (helper N x) n=_ at Y
    change FiveGram.fastRaw w.Kx w.h n=_ at F
    change FiveGram.score (projected δ r x) w.Kx (slope N x) (helper N x) w.h n _=_
    rw [FiveGram.score,g,Y,F]
    have b : w.b/w.Kx=slope N x := by change w.Kx*slope N x/w.Kx=_;field_simp
    have u : w.g/w.Kx=helper N x := by change w.Kx*helper N x/w.Kx=_;field_simp
    have price : priceScale δ r N c x=w.Kx:=rfl
    cases a with
    | third =>
      change _ + helper N x*_+w.h/(1-w.Kx)*_=factor _ _ _ _ _*_+oldCorrection w.Kx (w.g/w.Kx) w.h _
      rw [u];dsimp only [oldCorrection,factor]
      rw [price];ring
    | initial =>
      change _ + (-slope N x)*_+0/(1-w.Kx)*_=factor _ _ _ _ _*_+ (-(w.b/w.Kx)*_)
      rw [b];dsimp only [factor];rw [price];ring
    | pair i fst =>
      cases fst <;>
        change _ + (-slope N x)*_+0/(1-w.Kx)*_=factor _ _ _ _ _*_+ (-(w.b/w.Kx)*_) <;>
        rw [b] <;> dsimp only [factor] <;> rw [price] <;> ring
  | joint k plus =>
    let j:=gateDate (sweepLength c) burn k (.third : Gate P)
    change FiveGram.score _ w.Kx _ _ w.h (w.coefficients N burn j) (if plus then 3 else 4)=_
    rw [physical_hidden w _ _ _ rfl rfl ku]
    change (if plus then (w.atTime N burn j).p else (w.atTime N burn j).m)=_
    rw [w.core_trajectory N burn D.pp win.kp ku D.enter k .third]
    rfl
  | aux k s j plus =>
    let idx:=date burn k s (microSlot j plus)
    change FiveGram.score _ w.Kx _ _ w.h (w.coefficients N burn idx) (if plus then 3 else 4)=_
    rw [physical_hidden w _ _ _ rfl rfl ku]
    change (if plus then (w.atTime N burn idx).p else (w.atTime N burn idx).m)=_
    rw [w.aux_trajectory N burn D.pp win.kp ku D.enter k s j plus]
    exact w.aux_read k s j plus


lemma Prepared.raw_pivot (D : Prepared x δ r B N burn) (p : Pivot K P (sweepLength c)) :
    let w:=physical δ r N c x
    let idx:=sourceAddress burn p
    readout δ r N c x (w.coefficients N burn idx.1) idx.2=prescribed δ r c N x p := D.aligned.raw_pivot p

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
