import LongTails.Proofs.SeparableLogisticNestedPair.SaturatedTrajectory
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticPivotClock (length)
open SeparableLogisticShiftedCalibration (gateLog)
open ExpandedClock
noncomputable section
variable {δ r c B τ : ℝ} {K P : ℕ} {N : ℤ} {burn : ℕ} {x : Controls K P τ c Q}

lemma burn_bias (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    4/c^2*(ModularRead.M N:ℝ) ≤ (physical δ r N c x).b := by
  have cp : 0<c := by linarith only [S.cap]
  have np : 0<(N:ℝ) := by linarith only [S.size]
  have nn : (16:ℝ)*N≤c := by
    apply le_of_mul_le_mul_right (a:=δ) _ S.core.pos
    nlinarith only [S.core.normal,S.separated,S.core.pos]
  let k:=priceScale δ r N c x
  have a:1/c≤k := (div_le_iff₀ cp).mpr (by linarith only [(physicalPrice S.core S.size S.separated S.time.noise.le x).2.2.1,mul_comm c k])
  have s:=source S.size x
  let m:ℝ:=BurnScale.factor (N:ℝ)
  have mp:0<m:=by dsimp only [m];exact_mod_cast BurnScale.positive (N:ℝ)
  have p : (4/c)*m≤slope N x:=by
    apply le_trans _ s.1
    change (4/c)*m≤m/(4*(N:ℝ))
    rw [div_mul_eq_mul_div,div_le_div_iff₀ cp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right nn mp.le]
  have h:=mul_le_mul a p (by positivity : 0≤(4/c)*m) (physicalPrice S.core S.size S.separated S.time.noise.le x).1.le
  change 4/c^2*((BurnScale.factor (N:ℝ):ℤ):ℝ)≤_
  push_cast
  exact (show 4/c^2*m=(1/c)*((4/c)*m) by ring).le.trans h

lemma guard_bias (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    4/c^2 ≤ (physical δ r N c x).b :=
  (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤ModularRead.M N from (ModularRead.factorBounds (by exact_mod_cast S.size)).1))).trans (burn_bias S x)

lemma guard_base (S : Scales δ r N c τ Q P K) (hot : ThermalResolution.heat Q≤B) (M : Matches x δ r B N burn)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (k : Fin K) (s : Fin (2*P)) :
    let w:=physical δ r N c x
    let v:=slope N x;
    -(1/Q)≤(1-w.Kx*v^2)*gateLog (w.gates.source.inputs k) (.pair (rankRow s) (rankFirst s)) -
      v*avg (w.track k s 0) := by
  intro w v
  let a:=SeparableLogisticMixedPivots.Gate.pair (rankRow s) (rankFirst s)
  let p : Pivot K P (sweepLength c):=.core k a
  have F:=matched_read S M p
  have W:=Model.all_weights (tuned S x) p
  have low:=(unit_weight S x).trans W.1
  have E:=sourceErr_bound S hot len x p
  have G:=(ThermalResolution.inverse S.large hot low W.2 E).1
  rw [←F,add_sub_cancel_right] at G
  have V:w.b/w.Kx=v := by
    change (w.Kx*v)/w.Kx=v
    exact mul_div_cancel_left₀ v (tuned S x).kp.ne'
  have e:prescribed δ r c N x p=(1-w.Kx*v^2)*gateLog (w.gates.source.inputs k) a-
      v*avg (w.track k s 0) := by
    change _+(-(w.b/w.Kx)*avg (w.track k (rank (rankRow s) (rankFirst s)) 0))=_
    rw [V,unrank]
    change (1-w.Kx*v^2)*gateLog (w.gates.source.inputs k) a+(-v*avg (w.track k s 0))=_
    ring
  rw [←e];exact (abs_le.mp G).1

lemma raw_post (S : Scales δ r N c τ Q P K) (base : ∀k : Fin K,∀s : Fin (2*P),
      let w:=physical δ r N c x
      let v:=slope N x;
      -(1/Q)≤(1-w.Kx*v^2)*gateLog (w.gates.source.inputs k) (.pair (rankRow s) (rankFirst s)) -
        v*avg (w.track k s 0))
    {out : SeparableLogisticMixedEpoch.State}
    (run:SeparableLogisticGuardedRun.Run (gates x).source δ r ((N:ℝ)/2) (lower δ P)
      (2*(lower δ P/8)) (stream N burn) 0 (length burn K P) ⟨0,0,0⟩ out)
    (Ppos:0<P) (launch : (physical δ r N c x).atTime N burn (burn+1)=(physical δ r N c x).after (K*(2*P)))
    (s : Fin (horizon burn K P (sweepLength c))) (late : burn<s.val) (i : Fin 5) (h : Bool)
    (marking : (physical δ r N c x).calendarMark N burn s i=.sat h) :
    let w:=physical δ r N c x
    Model.signedGuard h (2*(1/Q)) (readout δ r N c x (w.coefficients N burn s) i) := by
  intro w
  have W:=tuned S x
  let v:=slope N x
  let u:=helper N x
  let mu:=lower δ P
  change w.Windows τ (1/Q) at W
  have src:=source S.size x
  have cp:0<c:=by linarith only [S.cap]
  have cp1:1≤c:=by linarith only [S.cap]
  have Qp:0<Q:=by linarith only [S.large]
  have beta:=guard_bias S x
  change 4/c^2≤w.b at beta
  have b2:2*(1/Q)≤w.b:=by
    apply le_trans _ beta
    rw [mul_one_div,div_le_div_iff₀ Qp (sq_pos_of_pos cp)]
    linarith only [S.resolution,sq_nonneg c]
  have dr:=heat_weight S x
  change 64/Q≤w.b*mu/8192 at dr
  rw [show (64:ℝ)/Q=64*(1/Q) by ring] at dr
  have W0:0≤w.b*mu/8192 := (by positivity : 0≤64*(1/Q)).trans dr
  have gain:=heat_gain S x
  change 64/Q≤w.b*(w.b*mu/8192) at gain
  rw [show (64:ℝ)/Q=64*(1/Q) by ring] at gain
  have muc : 100*τ≤3*mu := by
    simpa only [mu,lower] using (show 100*τ≤3*lower δ P by
      dsimp only [lower];linarith only [S.time.floor])
  have sr:=slope_room S x
  change 20*w.b≤τ ∧ 1/2≤1-w.Kx*v^2 at sr
  have v1:|v|≤1:=by rw [abs_of_pos src.2.2.1]; linarith only [src.2.2.2.1]
  have u2:|u|≤2:=by change |-2+25*slope N x/8|≤2;apply abs_le.mpr;constructor <;> linarith only [src.2.2.1,src.2.2.2.1]
  have ql:1/2≤w.q:=by dsimp only [Model.q];linarith only [W.ku]
  have dd:2*(1/Q)≤w.q*(w.b*mu/8192):=by
    have hq:=mul_le_mul_of_nonneg_right ql W0
    linarith only [hq,dr,(by positivity : 0≤1/Q)]
  have mid:2*(1/Q) ≤w.b*mu-1/Q:=by linarith only [dr,(by positivity : 0≤1/Q)]
  have sh:=Model.saturated_post (e:=2*(1/Q)) (v:=v) (u:=u) W rfl rfl v1 u2 sr.2
    (by change 2*(1/Q)+18*w.b≤(2*(mu/8))/2;linarith only [b2,sr.1,muc,W.bp])
    (by positivity [W.positive]) (by change 2*(1/Q)+1/Q≤w.b*(w.b*mu/8192);linarith only [gain,(by positivity : 0≤1/Q)]) dd mid b2
    base run Ppos launch s late i h marking
  change Model.signedGuard h (2*(1/Q)) (readout δ r N c x (w.coefficients N burn s) i) at sh
  exact sh

lemma matched_post (S : Scales δ r N c τ Q P K) (hot : ThermalResolution.heat Q≤B)
    (M : Matches x δ r B N burn) (len : (horizon burn K P (sweepLength c):ℝ)≤c^4)
    {out : SeparableLogisticMixedEpoch.State}
    (run:SeparableLogisticGuardedRun.Run (gates x).source δ r ((N:ℝ)/2) (lower δ P)
      (2*(lower δ P/8)) (stream N burn) 0 (length burn K P) ⟨0,0,0⟩ out)
    (Ppos:0<P) (launch : (physical δ r N c x).atTime N burn (burn+1)=(physical δ r N c x).after (K*(2*P)))
    (s : Fin (horizon burn K P (sweepLength c))) (late : burn<s.val) (i : Fin 5) (h : Bool)
    (marking : (physical δ r N c x).calendarMark N burn s i=.sat h) :
    let w:=physical δ r N c x
    Model.signedGuard h (1/Q) (readout δ r N c x (w.coefficients N burn s) i+
        thermalError δ r c B (1/Q) N burn x s i) := by
  intro w
  have sh:=raw_post S (guard_base S hot M len) run Ppos launch s late i h marking
  have gp:0≤B:=by linarith only [S.hot hot,S.large]
  have st:(s.val:ℝ)≤c^4 := (Nat.cast_le.mpr s.isLt.le).trans len
  have root:=ghost_bound gp (1/Q) (tailAt (K:=K) (P:=P) (J:=sweepLength c) N burn) (gram_unit S.core S.time S.size S.separated x) (fun j i=>readout δ r N c x (w.coefficients N burn j) i) s i
  have eb:|thermalError δ r c B (1/Q) N burn x s i|≤1/(10*B) := root.trans (S.temperature hot _ st)
  have me:=S.drift hot
  have ee:=abs_le.mp (eb.trans me)
  cases h
  · change 2*(1/Q)≤_ at sh
    change 1/Q≤_
    linarith only [ee.1,sh]
  · change _≤ -(2*(1/Q)) at sh
    change _≤ -(1/Q)
    linarith only [ee.2,sh]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
