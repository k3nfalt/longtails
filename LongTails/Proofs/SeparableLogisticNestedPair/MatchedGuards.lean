import LongTails.Proofs.SeparableLogisticNestedPair.SaturatedTrajectory
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticPivotClock (length)
open SeparableLogisticShiftedCalibration (gateLog)
open ExpandedClock
noncomputable section
variable {δ r c B τ : ℝ} {K P : ℕ} {N : ℤ} {burn : ℕ} {x : Controls K P τ c}

lemma guard_bias (S : Scales δ r N c τ P K) (x : Controls K P τ c) :
    4/c^2 ≤ (physical δ r N c x).b := by
  have cp : 0<c := by linarith only [S.cap]
  have np : 0<(N:ℝ) := by linarith only [S.size]
  have nn : (16:ℝ)*N≤c := by
    apply le_of_mul_le_mul_right (a:=δ) _ S.core.pos
    nlinarith only [S.core.normal,S.separated,S.core.pos]
  let k:=priceScale δ r N c x
  have a:1/c≤k := (div_le_iff₀ cp).mpr (by linarith only [(physicalPrice S.core S.size S.separated S.time.noise.le x).2.2.1,mul_comm c k])
  have s:=source S.size x
  have p : 4/c≤slope N x :=
    (by rw [div_le_div_iff₀ cp (by positivity : 0<4*(N:ℝ))];linarith only [nn] : 4/c≤1/(4*(N:ℝ))).trans s.1
  calc
    _ = (1/c)*(4/c) := by ring
    _ ≤ k*slope N x := mul_le_mul a p (by positivity) (physicalPrice S.core S.size S.separated S.time.noise.le x).1.le

lemma guard_base (S : Scales δ r N c τ P K) (hot : c^16≤B) (M : Matches x δ r B N burn)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (k : Fin K) (s : Fin (2*P)) :
    let w:=physical δ r N c x
    let v:=slope N x;
    -(1/c^7)≤(1-w.Kx*v^2)*gateLog (w.gates.source.inputs k) (.pair (rankRow s) (rankFirst s)) -
      v*avg (w.track k s 0) := by
  intro w v
  let a:=SeparableLogisticMixedPivots.Gate.pair (rankRow s) (rankFirst s)
  let p : Pivot K P (sweepLength c):=.core k a
  have F:=matched_read S M p
  have W:=Model.all_weights (tuned S x) p
  have low:=(min_weight S x).trans W.1
  have E:=sourceErr_bound S hot len x p
  have G:=(feedback_width (by linarith only [S.cap] : 100≤c) hot low W.2 E).1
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

lemma matched_post (S : Scales δ r N c τ P K) (hot : c^16≤B)
    (M : Matches x δ r B N burn) (len : (horizon burn K P (sweepLength c):ℝ)≤c^4)
    {out : SeparableLogisticMixedEpoch.State}
    (run:SeparableLogisticGuardedRun.Run (gates x).source δ r ((N:ℝ)/2) (lower δ P)
      (2*(lower δ P/8)) (stream N burn) 0 (length burn K P) ⟨0,0,0⟩ out)
    (Ppos:0<P) (launch : (physical δ r N c x).atTime N burn (burn+1)=(physical δ r N c x).after (K*(2*P)))
    (s : Fin (horizon burn K P (sweepLength c))) (late : burn<s.val) (i : Fin 5) (h : Bool)
    (marking : (physical δ r N c x).calendarMark N burn s i=.sat h) :
    let w:=physical δ r N c x
    Model.signedGuard h (1/c^6) (readout δ r N c x (w.coefficients N burn s) i+
        thermalError δ r c B (1/c^6) N burn x s i) := by
  intro w
  have W:=tuned S x
  let v:=slope N x
  let u:=helper N x
  let mu:=lower δ P
  change w.Windows τ (1/c^7) at W
  have src:=source S.size x
  have cp:0<c:=by linarith only [S.cap]
  have cp1:1≤c:=by linarith only [S.cap]
  have inv {k j : ℕ} (p:k≤j) : 1/c^j≤1/c^k:=one_div_le_one_div_of_le (pow_pos cp _) (pow_le_pow_right₀ cp1 p)
  have a:1/c^7≤1/c^6:=inv (by decide)
  have cc:4≤c^2:=by nlinarith only [mul_le_mul_of_nonneg_right S.cap cp.le,S.cap]
  have four:4*(1/c^6) ≤ 1/c^4 := by
    rw [mul_one_div,div_le_div_iff₀ (pow_pos cp _) (pow_pos cp _)]
    have e:=mul_le_mul_of_nonneg_right cc (pow_nonneg cp.le 4)
    nlinarith only [e]
  have beta:=guard_bias S x
  change 4/c^2≤w.b at beta
  have e6 : 2/c^6=2*(1/c^6) := by ring
  have e4 : 4/c^2=4*(1/c^2) := by ring
  have g6 : 4/c^6=4*(1/c^6) := by ring
  have b2:2/c^6≤w.b := by rw [e6]; rw [e4] at beta; linarith only [inv (k:=2) (j:=6) (by decide),beta,(by positivity : 0≤1/c^2)]
  have dr:=min_weight S x
  change 1/c^4≤w.b*mu/8192 at dr
  have W0:0≤w.b*mu/8192 := (by positivity : 0≤1/c^4).trans dr
  have gain : 4/c^6≤w.b*(w.b*mu/8192) := by
    calc
      _ = (4/c^2)*(1/c^4) := by ring
      _ ≤ _ := mul_le_mul beta dr (by positivity) W.bp.le
  have muc : 100*τ≤3*mu := by
    simpa only [mu,lower] using (show 100*τ≤3*lower δ P by
      dsimp only [lower];linarith only [S.time.floor])
  have sr:=slope_room S x
  change 20*w.b≤τ ∧ 1/2≤1-w.Kx*v^2 at sr
  have v1:|v|≤1:=by rw [abs_of_pos src.2.2.1]; linarith only [src.2.2.2.1]
  have u2:|u|≤2:=by change |-2+25*slope N x/8|≤2;apply abs_le.mpr;constructor <;> linarith only [src.2.2.1,src.2.2.2.1]
  have ql:1/2≤w.q:=by dsimp only [Model.q];linarith only [W.ku]
  have dd:2/c^6≤w.q*(w.b*mu/8192):=by
    have hq:=mul_le_mul_of_nonneg_right ql W0
    rw [e6];linarith only [hq,four,dr]
  have mid:2/c^6 ≤w.b*mu-1/c^7:=by rw [e6];linarith only [dr,four,a,(by positivity : 0≤1/c^6)]
  have sh:=Model.saturated_post (e:=2/c^6) (v:=v) (u:=u) W rfl rfl v1 u2 sr.2
    (by change 2/c^6+18*w.b≤(2*(mu/8))/2;linarith only [b2,sr.1,muc,W.bp])
    (by positivity [W.positive]) (by change 2/c^6+1/c^7≤w.b*(w.b*mu/8192);rw [e6];rw [g6] at gain;linarith only [gain,a,(by positivity : 0≤1/c^6)]) dd mid b2
    (guard_base S hot M len) run Ppos launch s late i h marking
  change Model.signedGuard h (2/c^6) (readout δ r N c x (w.coefficients N burn s) i) at sh
  have gp:0≤B:=(pow_nonneg cp.le 16).trans hot
  have st:(s.val:ℝ)≤c^4 := (Nat.cast_le.mpr s.isLt.le).trans len
  have root:=ghost_bound gp (1/c^6) (tailAt (K:=K) (P:=P) (J:=sweepLength c) N burn) (gram_unit S.core S.time S.size S.separated x) (fun j i=>readout δ r N c x (w.coefficients N burn j) i) s i
  have eb:|thermalError δ r c B (1/c^6) N burn x s i|≤1/(10*B) := root.trans (thermal_scale (by linarith only [S.cap]) hot st)
  have me:1/(10*B)≤1/c^6:=by
    apply one_div_le_one_div_of_le (pow_pos cp 6)
    linarith only [pow_le_pow_right₀ cp1 (show 6≤16 by decide),hot,gp]
  have ee:=abs_le.mp (eb.trans me)
  cases h
  · change 2/c^6≤_ at sh
    change 1/c^6≤_
    rw [e6] at sh
    linarith only [ee.1,sh]
  · change _≤ -(2/c^6) at sh
    change _≤ -(1/c^6)
    rw [e6] at sh
    linarith only [ee.2,sh]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
