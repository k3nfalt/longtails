import LongTails.Proofs.SeparableLogisticNestedPair.ShootingScales

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}
open SeparableLogisticBoxInverse (odds)
open SeparableLogisticMixedPivots (Gate)
open ExpandedClock (horizon)
variable {K P : ℕ} {τ : ℝ}
noncomputable section

def sourceErr (δ r c B : ℝ) (N : ℤ) (burn : ℕ) (x : Controls K P τ c Q) (p : Pivot K P (sweepLength c)) :=
  let j := sourceAddress burn p
  thermalError δ r c B (1/Q) N burn x j.1 j.2

def desired (δ r c B : ℝ) (N : ℤ) (burn : ℕ) (x : Controls K P τ c Q) (p : Pivot K P (sweepLength c)) :=
  odds ((physical δ r N c x).weight p)/B-sourceErr δ r c B N burn x p

def factor (δ r c N : ℝ) (x : Controls K P τ c Q) :=
  1-priceScale δ r N c x*(slope N x)^2

def feedback (δ r c B : ℝ) (N : ℤ) (burn : ℕ) (x : Controls K P τ c Q) :
    Axis K P (sweepLength c) → ℝ :=
  let w:=physical δ r N c x
  let a:=(gates x).source.target δ r ((N:ℝ)/2)
  let first:=w.after (K*(2*P))
  Sum.elim ![a 0,a 1,a 2,first.p/w.b,first.m/w.b] (fun p=>match p with
    | .core k g => (desired δ r c B N burn x p - w.correction k g)/factor δ r c N x
    | _ => desired δ r c B N burn x p)

variable {δ r c B : ℝ} {N : ℤ} {burn : ℕ}

lemma sourceErr_bound (S : Scales δ r N c τ Q P K) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4)
    (x : Controls K P τ c Q) (p : Pivot K P (sweepLength c)) :
    |sourceErr δ r c B N burn x p|≤1/(10*B) := by
  let j := sourceAddress burn p
  have cp : 0<c := by linarith only [S.cap]
  have bp : 0≤B := by linarith only [S.hot hot,S.large]
  have cap : (j.1.val:ℝ)≤c^4 := (Nat.cast_le.mpr j.1.isLt.le).trans len
  apply (ghost_bound bp _ _ (gram_unit S.core S.time S.size S.separated x) _ j.1 j.2).trans
  exact S.temperature hot _ cap

lemma feedback_box (S : Scales δ r N c τ Q P K) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (x : Controls K P τ c Q) :
    feedback δ r c B N burn x ∈ Controls K P τ c Q := by
  let w:=physical δ r N c x
  have win:=tuned S x
  have first:=Model.chart_at win (K*(2*P)) le_rfl
  let start:=w.after (K*(2*P))
  have cap : start.p+start.m≤w.b/64 := first.2.2
  have ps : 0≤start.p := first.1
  have ms : 0≤start.m := first.2.1
  have bp : 0<w.b := win.bp
  have lo (v : ℝ) (vn : 0≤v) (vs : v≤w.b/64) : 0≤v/w.b ∧ v/w.b≤1/64 :=
    ⟨div_nonneg vn bp.le,(div_le_iff₀ bp).mpr (by linarith only [vs])⟩
  have pfit:=lo _ ps (by linarith only [cap,ms])
  have mfit:=lo _ ms (by linarith only [cap,ps])
  have target:=SeparableLogisticShiftedOutput.target_box S.core S.time _ (gateFit x S.time.noise.le).core
  have gatesOK (p : Pivot K P (sweepLength c)) :
      low τ (1/Q) (.inr p)≤feedback δ r c B N burn x (.inr p) ∧
        feedback δ r c B N burn x (.inr p)≤high τ (1/Q) (.inr p) := by
    have er:=sourceErr_bound S hot len x p
    have range:=Model.all_weights win p
    have wid:=ThermalResolution.inverse S.large hot ((unit_weight S x).trans range.1) range.2 er
    cases p with
    | core k a =>
      have bounds:=slope_room S x
      exact abs_le.mp (Model.coreFeedback win S.large hot (unit_weight S x)
        ⟨S.small,bounds.1⟩ bounds.2 k a er)
    | joint k plus => exact abs_le.mp wid.1
    | aux k s j plus =>
      have val:=Model.aux_weight win k s j plus
      have u : w.weight (.aux k s j plus)≤1/4 := val.2.trans (by linarith only [win.bk,win.ku])
      exact ⟨wid.2 u,(abs_le.mp wid.1).2⟩
  have all (i : Axis K P (sweepLength c)) :
    low τ (1/Q) i≤feedback δ r c B N burn x i ∧ feedback δ r c B N burn x i≤high τ (1/Q) i := by
    cases i with
    | inr p => exact gatesOK p
    | inl i =>
      fin_cases i
      · exact abs_le.mp target.1
      · exact abs_le.mp target.2.1
      · exact target.2.2
      · exact pfit
      · exact mfit
  exact ⟨fun i=>(all i).1,fun i=>(all i).2⟩

lemma correction_cont {X : Type*} [TopologicalSpace X] {J : ℕ} {w : X→Model K P J} (cw : ContinuousModel w)
    (k : Fin K) (a : Gate P) : Continuous (fun x=>(w x).correction k a) := by
  let st (x:X) := (w x).coreChart k a
  have pair:=coreChart_cont cw k a
  have av : Continuous (fun x=>avg (st x)) := (pair.1.add pair.2).div_const _
  have sk : Continuous (fun x=>skew (st x)) := (pair.1.sub pair.2).div_const _
  have k0 (x:X) := (cw.kp x).ne'
  have k1 (x:X) := (sub_pos.mpr (cw.ku x)).ne'
  cases a with
  | third => exact (((cw.g.div cw.kx k0).mul av).add ((cw.h.div (continuous_const.sub cw.kx) k1).mul sk))
  | initial | pair _ _ => exact ((cw.b.div cw.kx k0).neg).mul av

lemma feedback_cont (S : Scales δ r N c τ Q P K) (i : Axis K P (sweepLength c)) :
    Continuous (fun x : Controls K P τ c Q=>feedback δ r c B N burn x i) := by
  let X:=Controls K P τ c Q
  let w:=physical δ r N c (K:=K) (P:=P) (J:=sweepLength c) (τ:=τ) (t:=1/Q)
  have cp : 0<c := by linarith only [S.cap]
  have cw : ContinuousModel w := physicalContinuous S.core S.time S.size cp S.separated
  have ea (p : Pivot K P (sweepLength c)) : Continuous (fun x:X=>sourceErr δ r c B N burn x p) :=
    thermal_cont S.core S.time S.size cp S.separated burn _ _
  have target (p : Pivot K P (sweepLength c)) : Continuous (fun x:X=>desired δ r c B N burn x p) := by
    have weight := weight_cont cw p
    have wp (x:X) : 0<(w x).weight p :=
      (by positivity : 0<1/c^4).trans_le ((min_weight S x).trans (Model.all_weights (tuned S x) p).1)
    have wu (x:X) : 0<1-(w x).weight p := by linarith only [(Model.all_weights (tuned S x) p).2]
    have lr := ((continuous_const.sub weight).div weight (fun x=>(wp x).ne')).log
      (fun x=>(div_pos (wu x) (wp x)).ne')
    exact (lr.div_const B).sub (ea p)
  have b0 (x:X) : (w x).b≠0 := (tuned S x).bp.ne'
  cases i with
  | inl i =>
    have l := after_cont cw (K*(2*P))
    fin_cases i
    · exact targetContinuous S.core S.time 0
    · exact targetContinuous S.core S.time 1
    · exact targetContinuous S.core S.time 2
    · exact l.1.div cw.b b0
    · exact l.2.div cw.b b0
  | inr p =>
    cases p with
    | core k a =>
      have slope' : Continuous (fun x:X=>slope N x) := by
        have z := cw.b.div cw.kx (fun x=>(cw.kp x).ne')
        convert z using 1
        funext x
        change slope N x=priceScale δ r N c x*slope N x/priceScale δ r N c x
        have nz : priceScale δ r N c x≠0 := (cw.kp x).ne'
        field_simp [nz]
      exact ((target _).sub (correction_cont cw k a)).div (continuous_const.sub (cw.kx.mul (slope'.pow 2)))
        (fun x=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (slope_room S x).2).ne')
    | aux _ _ _ _ | joint _ _ => exact target _

lemma fixed (S : Scales δ r N c τ Q P K) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) :
    ∃ x : Controls K P τ c Q,feedback δ r c B N burn x=x.val := by
  have cp : 0<c := by linarith only [S.cap]
  exact simultaneous S.time.noise.le (by positivity [show 0<Q by linarith only [S.large]]) _ (feedback_cont S) (feedback_box S hot len)

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
