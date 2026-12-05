import LongTails.Proofs.SeparableLogisticNestedPair.EarlySaturation
import LongTails.Proofs.SeparableLogisticNestedPair.OutputSeparation

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}
open ExpandedClock
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
noncomputable section
variable {K P burn : ℕ} {τ δ r c B : ℝ} {N : ℤ} {x : Controls K P τ c Q}

lemma Prepared.unsaturated (D : Prepared x δ r B N burn) (bp : 0<B) (t : Fin (horizon burn K P (sweepLength c)))
    (i : Fin 5) (marking : tailAt (K:=K) (P:=P) (J:=sweepLength c) N burn t i=none) :
    let w:=physical δ r N c x
    w.amount (w.calendarMark N burn t i)=Real.sigmoid (-(B*(readout δ r N c x (w.coefficients N burn t) i+
      thermalError δ r c B (1/Q) N burn x t i))) := by
  intro w
  rw [tail_eq w] at marking
  cases tag:w.calendarMark N burn t i with
  | half =>
    have time:=half_zero w N burn t i tag
    rw [time]
    change 1/2=Real.sigmoid (-(B*(FiveGram.score _ _ _ _ _ 0 i+0)))
    have eq : FiveGram.score (projected δ r x) w.Kx (slope N x) (helper N x) w.h 0 i=0 := by
      fin_cases i <;> simp [FiveGram.score,FiveGram.coreReads,FiveGram.meanRaw,FiveGram.fastRaw]
    rw [eq];simp [Real.sigmoid_zero,one_div]
  | sat h => rw [tag] at marking;contradiction
  | gate p => exact D.proper bp t i p tag

lemma Prepared.sat_tag (D : Prepared x δ r B N burn) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (t : Fin (horizon burn K P (sweepLength c)))
    (i : Fin 5) (h : Bool) (tag : tailAt (K:=K) (P:=P) (J:=sweepLength c) N burn t i=some h) :
    let w:=physical δ r N c x
    w.amount (w.calendarMark N burn t i)=(if h then 1 else 0) ∧
      Model.signedGuard h (1/Q) (readout δ r N c x (w.coefficients N burn t) i+
        thermalError δ r c B (1/Q) N burn x t i) := by
  intro w
  rw [tail_eq w] at tag
  obtain marking : w.calendarMark N burn t i=.sat h := by
    cases u:w.calendarMark N burn t i <;> simp_all [Mark.tail]
  exact ⟨by rw [marking];rfl,D.saturated hot len t i h marking⟩

lemma Prepared.miss {p : Params} (D : Prepared x δ r B N burn) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (hn : (p.n:ℕ)=5) {g : ℝ}
    (gp:0<g) (rp:0<p.R) (gam:p.R*g=p.γ) (fee:c*g^2=1) (gap:5*p.ε<max (1/c^4) (1/Q))
    (T:ℕ) (stop:T<horizon burn K P (sweepLength c)) :
    ∃ I : Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let w:=physical δ r N c x
  let f:=projected δ r x
  let v:=slope N x
  let u:=helper N x
  let read:=readout δ r N c x
  have box:=(gateFit x D.S.time.noise.le).core
  have cp : 0<c := by linarith only [D.S.cap]
  have bp:0<B:=by linarith only [D.S.hot hot,D.S.large]
  have S:=D.S.core
  have fm : 0≤f.m:=S.pos.le.trans (S.bounds box.1 box.2.1).1.m_range.1
  have fs : 0≤f.s:=by
    have lo:=(S.bounds box.1 box.2.1).2.1
    change 46/100≤f.s*((N:ℝ)/2) at lo
    exact (pos_of_mul_pos_left (by linarith only [lo] : 0<f.s*((N:ℝ)/2))
      (by linarith only [D.S.size])).le
  have W:=tuned D.S x
  have ku:w.Kx<1:=W.ku.trans_lt (by norm_num)
  have scale : 0<1-w.Kx*v^2:=(physicalPrice S D.S.size D.S.separated D.S.time.noise.le x).2.2.2.2
  have src:=source D.S.size x
  have cal:=FiveGram.calibratedAt (N:=(N:ℝ)) (y:=launch x true) (z:=launch x false) hn S box.1 box.2.1 (by linarith only [D.S.separated] : 1000≤c*δ)
    src.2.2.1 src.2.2.2.1 src.2.2.2.2 gp rp gam fee
  have hs : w.Kx*(v*(launch x true-launch x false)/(N:ℝ))=w.h:=by change _=w.Kx*v*(launch x true-launch x false)/(N:ℝ);ring
  have geom : margin (FiveGram.data hn f w.Kx v u w.h)=p.γ ∧ radius (FiveGram.data hn f w.Kx v u w.h)=p.R := by
    rw [←hs];exact cal.2.2.2
  refine ⟨⟨_,geom⟩,?_⟩
  have rn : (p.n:ℝ)=5:=by exact_mod_cast hn
  have clock:=replay (B:=B) (d:=1/Q) (burn:=burn) (T:=T) W.kp ku scale fm fs
    (fun j hj=>D.unsaturated bp ⟨j,hj.trans stop⟩)
    (fun j hj=>D.sat_tag hot len ⟨j,hj.trans stop⟩)
  refine FiveGram.execute hn f W.kp ku scale fm fs rp (by rw [rn];field_simp) T
    (FiveGram.counts B read) (fun j i=>Real.sigmoid (-(B*read (FiveGram.counts B read j) i)))
    rfl (fun _ _ _=>rfl) (fun _ _ _=>rfl) ?_
  intro j hj
  let t:Fin (horizon burn K P (sweepLength c)):=⟨j,hj.trans_lt stop⟩
  exact true_hot D.S bp.le gap t (D.unsaturated bp t) (fun i tag=>(D.sat_tag hot len t i true tag).2) (clock j hj)
end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
