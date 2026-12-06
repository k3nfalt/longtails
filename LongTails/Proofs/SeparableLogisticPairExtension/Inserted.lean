import LongTails.Proofs.SeparableLogisticPairExtension.Matched

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

lemma Matched.endChart {h : ℕ} (hc : h<C) :
    chartAtOld δ r v N b x (Dates.time b P J h)=(D x).endOfSweep (C-1-h) := by
  let t:=Dates.time b P J h
  have late:b<t:=by dsimp only [t,Dates.time];exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (by simpa only [←Nat.add_assoc] using Nat.le_add_right (b+1) (h+(h/(2*J)+3*(h/(2*J)/(2*P)))))
  have gap: t<Dates.time b P J (h+1):=(Dates.gap b P J h M.Z.jp M.Z.pp).1
  have atBlock:Clock.oldBlock b P J C t=h:=
    Clock.blockAt b P J 0 C t h M.Z.jp M.Z.pp hc (by simp [Clock.start,t])
      (by simpa [Clock.start] using gap)
  have rev:C-1-(C-1-h)=h:=by omega
  have weight:(D x).weight (C-1-h)=Dates.cumulative (W x) N b (Dates.time b P J (h+1))-
    Dates.cumulative (W x) N b t:=by
    change Dates.cumulative _ _ _ (Dates.time _ _ _ (C-1-(C-1-h)+1))-_ = _
    rw [rev]
  change chartAtOld δ r v N b x t=_
  simp only [chartAtOld,ite_eq_right (by omega : t≠0),ite_eq_right (by omega : ¬t≤b),atBlock,
    Schedule.endOfSweep,weight]

lemma Matched.gateBound (s : Fin (ExpandedClock.horizon b K P J)) (i : Fin 5)
    (p : Pivot K P J) (marking : (W x).calendarMark N b s i=.gate p) :
    |raw δ r v N b x (.old s.val) i.succ.succ|≤1/H := by
  have loc:=inverseAddress b N (ModularRead.excess N (s.val-1)) s i p
    (by simpa only [Model.calendarMark,dite_eq_left s.isLt] using marking)
  have target:=M.gate p
  dsimp only at target
  rw [loc] at target
  let site:=Clock.oldDate b P J L C s.val
  have stamp:=Clock.namedOld b P J L C s.val M.Z.pp M.Z.jp
    (by rw [Dates.endDate b K P J M.Z.pp M.Z.jp];exact s.isLt)
  have er:=M.Z.ghostBound x stamp.1.le i.succ.succ
  have qp:0<Q:=by linarith only [M.Z.scales.large]
  have sc:=(M.Z.both x).1.rates.2.2.2.2.2.2.1
  rw [←M.Z.calibrated] at sc
  have small:1/H≤1/Q:=one_div_le_one_div_of_le qp (by linarith only [sc,qp])
  have w:=Model.all_weights (tuned M.Z.scales (old x)) p
  have a:=ThermalResolution.inverse M.Z.hp M.Z.heat
    (small.trans ((unit_weight M.Z.scales (old x)).trans w.1)) w.2 er
  change raw δ r v N b x (.old s.val) i.succ.succ+drift δ r v B N b x site i.succ.succ=
    SeparableLogisticBoxInverse.odds ((W x).weight p)/B at target
  rw [eq_sub_of_add_eq target]
  exact a.1

lemma Matched.auxFloor {h : ℕ} (hc : h<C) (i : Fin 5) :
    -(1/H)≤raw δ r v N b x (.old (Dates.time b P J h)) i.succ.succ := by
  obtain ⟨t,k,s,j,side,eq,read⟩:=Dates.active N b h hc M.Z.pp M.Z.jp
  rw [←eq]
  have alt:(W x).calendarMark N b t i=.sat false ∨
      (W x).calendarMark N b t i=.gate (.aux k s j side):=by
    simp only [Model.calendarMark,dite_eq_left t.isLt,read]
    cases side <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases alt with no|yes
  · have late:b<t.val:=by rw [eq];dsimp only [Dates.time];exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (by simpa only [←Nat.add_assoc] using Nat.le_add_right (b+1) (h+(h/(2*J)+3*(h/(2*J)/(2*P)))))
    have g:=M.afterGuard late i false no
    change 2/H≤_ at g
    have hp:0<H:=by linarith only [M.Z.hp]
    exact ((neg_nonpos.mpr (one_div_pos.mpr hp).le).trans (div_nonneg (by norm_num) hp.le) : -(1/H)≤2/H).trans g
  · exact (abs_le.mp (M.gateBound t i _ yes)).1

lemma Matched.inserted {h j : ℕ} (hc : h<C) (ij : j<L) (side : Bool) (i : Fin 5) :
    2/H≤raw δ r v N b x (.pair h j side) i.succ.succ := by
  let R:=C-1-h
  let k:=rate x
  let U:=u S x
  let β:=k/(2*S)
  let d:=D x
  let w:=W x
  let m:=w.b*SeparableLogisticMixedPivots.lower w.δ P/8192
  let raw₀:=U.unit k*readout δ r N v (old x) (w.coefficients N b (Dates.time b P J h)) i
  let end₀:=d.endOfSweep R
  obtain ⟨G,A⟩:=M.Z.both x
  have hr:R<C:=by dsimp only [R];omega
  have floor:=M.auxFloor hc i
  change -(1/H)≤raw₀+U.correction k (chartAtOld δ r v N b x (Dates.time b P J h)).p
    (chartAtOld δ r v N b x (Dates.time b P J h)).m at floor
  rw [M.endChart hc] at floor
  have paid (a : ℕ) (ha : a<L) := A.phases hr ha
  have P:=correction_window (u:=U) G.rates.1 (G.rates.2.1.trans_lt (by norm_num)) A.ul A.vl
    A.bp.le (show 0≤β*m/8192 by positivity [A.bp,A.mp]) end₀ (d.left R) (d.right R) L raw₀
    (fun a ha=>⟨(paid a ha).1,(paid a ha).2.1⟩) ij
  have bud:=G.rates.2.2.2.2.2.2.2.2.1
  change 4/H≤β*(β*m/8192) at bud
  change -(1/H)≤raw₀+U.correction k end₀.p end₀.m at floor
  have n₂:2/H=2*(1/H):=by ring
  have n₄:4/H=4*(1/H):=by ring
  rw [n₄] at bud
  cases side
  · change 2/H≤raw₀+U.correction k (d.stage R (j+1)).p (d.stage R (j+1)).m
    have g:=P.2
    change raw₀+U.correction k end₀.p end₀.m+β*(β*m/8192)≤
      raw₀+U.correction k (d.stage R (j+1)).p (d.stage R (j+1)).m at g
    rw [n₂]
    linarith only [floor,bud,g,one_div_pos.mpr (show 0<H by linarith only [M.Z.hp])]
  · change 2/H≤raw₀+U.correction k (d.pre R j true).p (d.pre R j true).m
    have g:=P.1
    change raw₀+U.correction k end₀.p end₀.m+β*(β*m/8192)≤
      raw₀+U.correction k (d.pre R j true).p (d.pre R j true).m at g
    rw [n₂]
    linarith only [floor,bud,g,one_div_pos.mpr (show 0<H by linarith only [M.Z.hp])]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

lemma Matched.earlyOld {j : ℕ} (hj:j<b) (i : Fin 5) (side : Bool)
    (marking:(W x).calendarMark N b (j+1) i=.sat side) :
    Model.signedGuard side (2/H) (raw δ r v N b x (.old (j+1)) i.succ.succ) := by
  let w:=W x
  let U:=u S x
  let k:=rate x
  let z:=chartAtOld δ r v N b x (j+1)
  let g:=readout δ r N v (old x) (w.coefficients N b (j+1)) i
  let m : ℝ := ModularRead.M N
  let d:=w.b/(32*m)
  have fee:=burn_bias M.Z.scales (old x)
  have hn:100≤N:=by linarith only [M.initial.integers]
  have mp : 0<m:=by dsimp only [m];exact_mod_cast (ModularRead.factorBounds hn).1
  have dl:1/(8*v^2)≤d:=by
    change 4/v^2*m≤w.b at fee
    apply (le_div_iff₀ (by positivity : 0<32*m)).mpr
    convert fee using 1; ring
  have gain:=M.initial.raw_burn hj i
  have step:=burn_dose w N hj i
  rw [marking] at step
  change (if ModularRead.stepWeights N (ModularRead.excess N j) (Startup.integerState N j) i=1
    then g≤ -d else d≤g) at gain
  rw [←step] at gain
  have correction:=M.earlyCorrection hj
  change -(1/(1024*v^2))≤U.correction k z.p z.m ∧ U.correction k z.p z.m≤0 at correction
  have unit:1/2≤U.unit k:=(M.Z.fit x).1
  have vp:0<v:=by linarith only [M.Z.large]
  have cp:1≤c:=by linarith only [M.Z.big]
  have power : 1024*v^2≤H:=by
    have small:1024*v≤c:=by linarith only [M.Z.cheap,vp]
    have order:v≤c:=by linarith only [small,vp]
    calc 1024*v^2=(1024*v)*v:=by ring
         _≤c*c:=mul_le_mul small order vp.le (by linarith)
         _=c^2:=by ring
         _≤c^12:=pow_le_pow_right₀ cp (by decide)
  have sep:=one_div_le_one_div_of_le (show 0<1024*v^2 by positivity) power
  have ratio:1/(8*v^2)=128*(1/(1024*v^2)):=by ring
  have nn:=one_div_pos.mpr (show 0<1024*v^2 by positivity)
  have hh:2/H=2*(1/H):=by ring
  cases side
  · norm_num [Model.amount] at gain
    have pos:0≤g:=by linarith only [gain,dl,ratio,nn]
    have p:=mul_le_mul_of_nonneg_right unit pos
    change 2/H≤U.unit k*g+U.correction k z.p z.m
    rw [hh]
    linarith only [gain,p,correction.1,dl,ratio,nn,sep]
  · norm_num [Model.amount] at gain
    have neg:g≤0:=by linarith only [gain,dl,ratio,nn]
    have p:=mul_le_mul_of_nonpos_right unit neg
    change U.unit k*g+U.correction k z.p z.m≤ -(2/H)
    rw [hh]
    linarith only [gain,p,correction.2,dl,ratio,nn,sep]

lemma Matched.earlyExtra {j : ℕ} (hj:j<b) :
    2/H≤raw δ r v N b x (.old (j+1)) 0 ∧ 2/H≤raw δ r v N b x (.old (j+1)) 1 := by
  obtain ⟨G,A⟩:=M.Z.both x
  let β:=rate x/(2*S)
  let m:=(W x).b*SeparableLogisticMixedPivots.lower (W x).δ P/8192
  have low:=A.heat
  change 65536*(1/H)≤β*m at low
  have ub:β*m≤β:=mul_le_of_le_one_right A.bp.le G.doseCap
  have nn:=one_div_pos.mpr (show 0<H by linarith only [M.Z.hp])
  have small:2/H≤β:=by rw [show 2/H=2*(1/H) by ring];linarith only [ub,low,nn]
  have E:=M.earlyChart hj
  exact ⟨small.trans (A.ul.trans E.1),small.trans (A.vl.trans E.2.2.1)⟩

lemma Matched.opposite {h j : ℕ} (hc:h<C) (jc:j<L) (side : Bool) :
    2/H≤raw δ r v N b x (.pair h j side) (if side then 1 else 0) := by
  obtain ⟨_,A⟩:=M.Z.both x
  let d:=D x
  let β:=rate x/(2*S)
  let m:=(W x).b*SeparableLogisticMixedPivots.lower (W x).δ P/8192
  have lower:=A.heat
  change 65536*(1/H)≤β*m at lower
  have positive : 0≤β*m/8192:=by positivity [A.bp,A.mp]
  have gain:=mul_le_mul_of_nonneg_right A.qlo positive
  have sep:2/H≤d.rate*(β*m/8192):=by
    rw [show 2/H=2*(1/H) by ring]
    have hn:=one_div_pos.mpr (show 0<H by linarith only [M.Z.hp])
    linarith only [lower,gain,hn]
  have fit:=A.phases (show C-1-h<C by omega) jc
  cases side
  · exact sep.trans fit.2.2.2.2.2
  · exact sep.trans fit.2.2.2.2.1

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family
