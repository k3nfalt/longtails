import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

structure Inputs (L c:ℝ):Prop where
  positive:0<L
  logPos:0<Real.log L
  deep:64≤Real.log (Real.log L)
  margin:128≤c
  room:2^16*c^2*Real.log L≤L

structure ThermalInputs (L c:ℝ):Prop where
  positive:0<L
  logPos:0<Real.log L
  deep:64≤Real.log (Real.log L)
  margin:128≤c
  room:2^16*c*Real.log L≤L

lemma Inputs.toThermal {L c:ℝ} (h:Inputs L c) : ThermalInputs L c := by
  have m:=h.margin
  have up:c≤c^2:=by nlinarith only [sq_nonneg (c-1),m]
  exact ⟨h.positive,h.logPos,h.deep,h.margin,
    (by nlinarith only [h.room,mul_le_mul_of_nonneg_right up h.logPos.le])⟩

noncomputable def slack (L c:ℝ):ℝ:=max 1 (c/(Real.log L*Real.log (Real.log L)))
noncomputable def degree (L c:ℝ):ℕ:=⌊c-4-slack L c⌋₊
noncomputable def clock (L c:ℝ):ℕ:=⌊L-64*c*Real.log L⌋₊
noncomputable def weight (L c:ℝ):ℕ:=⌈Real.log (16*c/slack L c)⌉₊+12
noncomputable def horizon (L c:ℝ):ℕ:=(clock L c+degree L c).choose (degree L c)/(weight L c)^(degree L c)

lemma scales {L:ℝ} (lp:0<L) (zp:0<Real.log L) (deep:64≤Real.log (Real.log L)) :
    let z:=Real.log L
    let Q:=Real.log z
    1024≤z ∧ 32*Q≤z ∧ 2^20*z^8≤L := by
  intro z Q
  have qp:64≤Q:=deep
  have a:=Real.log_le_sub_one_of_pos (show 0<z/64 by positivity)
  rw [Real.log_div zp.ne' (by norm_num),show (64:ℝ)=2^6 by norm_num,Real.log_pow] at a
  push_cast at a
  have zz:1024≤z:=by linarith only [a,qp,Real.log_two_lt_d9]
  have zq:32*Q≤z:=by linarith only [a,qp,zz,Real.log_two_lt_d9]
  have big:2^20*z^8≤L:=by
    apply (Real.log_le_log_iff (by positivity) lp).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    push_cast;linarith only [zq,qp,Real.log_two_lt_d9]
  exact ⟨zz,zq,big⟩

lemma enough {L c:ℝ} (lp:0<L) (zp:0<Real.log L) (deep:64≤Real.log (Real.log L))
    (cp:0≤c) (bound:c≤Real.log L*Real.log (Real.log L)) : 2^16*c^2*Real.log L≤L := by
  let z:=Real.log L
  let Q:=Real.log z
  obtain ⟨zz,zq,big⟩:=scales lp zp deep
  have cq:c≤z^2:=by nlinarith only [bound,mul_le_mul_of_nonneg_left (show Q≤z by linarith only [zq,deep]) zp.le]
  have w:=mul_le_mul_of_nonneg_right (mul_self_le_mul_self cp cq) zp.le
  have poly:z^5≤z^8:=pow_le_pow_right₀ (by linarith only [zz]) (by decide)
  nlinarith only [w,poly,big,pow_nonneg zp.le 8]

lemma thermalGeometry {L c:ℝ} (h:ThermalInputs L c) :
    let z:=Real.log L
    let Q:=Real.log z
    let v:=slack L c
    let d:=degree L c
    let b:=clock L c
    let K:=weight L c
    1024≤z ∧ 32*Q≤z ∧ 1≤v ∧ v≤c/4 ∧ 2≤d ∧
    (d:ℝ)+4+v≤c ∧ c<(d:ℝ)+5+v ∧ 1≤K ∧
    (K:ℝ)≤Q+Real.log Q+17 ∧ (b:ℝ)≤L-64*c*z ∧
    L-64*c*z<(b:ℝ)+1 ∧ Real.log c≤z := by
  intro z Q v d b K
  have zp:=h.logPos
  have qp:64≤Q:=h.deep
  have cm:=h.margin
  have cp:0<c:=by linarith
  have qpos:0<Q:=by linarith
  obtain ⟨zz,zq,_⟩:=scales h.positive h.logPos h.deep
  change 1024≤z at zz
  change 32*Q≤z at zq
  have v1:1≤v:=le_max_left ..
  have vp:=zero_lt_one.trans_le v1
  have vc:v≤c/4:=by
    apply max_le (by linarith only [cm]) _
    rw [div_le_div_iff₀ (mul_pos zp qpos) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul zz qp (by norm_num) zp.le) cp.le,cp]
  have dp:2≤d:=Nat.le_floor (by push_cast;linarith only [cm,vc])
  have dlow:=Nat.floor_le (show 0≤c-4-v by linarith only [cm,vc])
  have dhigh:=Nat.lt_floor_add_one (c-4-v)
  change (d:ℝ)≤c-4-v at dlow
  change c-4-v<(d:ℝ)+1 at dhigh
  have wh:16*c/v≤16*z*Q:=by
    have hh: c/(z*Q)≤v:=le_max_right ..
    rw [div_le_iff₀ (mul_pos zp qpos)] at hh
    apply (div_le_iff₀ vp).mpr;linarith only [mul_le_mul_of_nonneg_left hh (by norm_num : 0≤(16:ℝ)),show 16*(v*(z*Q))=16*z*Q*v by ring]
  have fee:1≤16*c/v:=by apply (le_div_iff₀ vp).mpr;linarith only [vc,cp]
  have pos:=zero_lt_one.trans_le fee
  have lcost:=Real.log_le_log pos wh
  rw [Real.log_mul (by positivity) qpos.ne',Real.log_mul (by norm_num) zp.ne',show (16:ℝ)=2^4 by norm_num,Real.log_pow] at lcost
  push_cast at lcost
  have ceil:=Nat.ceil_lt_add_one (Real.log_nonneg fee)
  have k1:1≤K:=by dsimp only [K,weight];omega
  have limit:(K:ℝ)≤Q+Real.log Q+17:=by
    dsimp only [K,weight];push_cast;linarith only [ceil,lcost,Real.log_two_lt_d9]
  have co:64*c*z≤L:=by nlinarith only [h.room,mul_nonneg cp.le zp.le]
  have cx:c≤L:=by nlinarith only [h.room,mul_le_mul_of_nonneg_left zz cp.le,cp]
  refine ⟨zz,zq,v1,vc,dp,by linarith only [dlow],by linarith only [dhigh],k1,limit,
    Nat.floor_le (sub_nonneg.mpr co),Nat.lt_floor_add_one _,Real.log_le_log cp cx⟩

lemma geometry {L c:ℝ} (h:Inputs L c) :
    let z:=Real.log L
    let Q:=Real.log z
    let v:=slack L c
    let d:=degree L c
    let b:=clock L c
    let K:=weight L c
    1024≤z ∧ 32*Q≤z ∧ 1≤v ∧ v≤c/4 ∧ 2≤d ∧
    (d:ℝ)+4+v≤c ∧ c<(d:ℝ)+5+v ∧ 1≤K ∧
    (K:ℝ)≤Q+Real.log Q+17 ∧ (b:ℝ)≤L-64*c*z ∧
    L*(1-1/c)≤(b:ℝ)+1 ∧ Real.log c≤z/2 := by
  intro z Q v d b K
  obtain ⟨zz,zq,v1,vc,dp,dl,du,k1,limit,bt,bot,_⟩:=thermalGeometry h.toThermal
  have cm:=h.margin
  have cp:0<c:=by linarith
  have zp:=h.logPos
  change 1024≤z at zz
  change L-64*c*z<(b:ℝ)+1 at bot
  have room:2^16*c^2*z≤L:=h.room
  have cx:c^2≤L:=by nlinarith only [room,mul_le_mul_of_nonneg_left zz (sq_nonneg c),sq_nonneg c]
  have lg:=Real.log_le_log (sq_pos_of_pos cp) cx
  rw [Real.log_pow] at lg;push_cast at lg
  have enough:64*c*z≤L/c:=by apply (le_div_iff₀ cp).mpr;nlinarith only [room,mul_nonneg (sq_nonneg c) zp.le]
  refine ⟨zz,zq,v1,vc,dp,dl,du,k1,limit,bt,?_,by linarith only [lg]⟩
  rw [mul_sub,mul_one,←div_eq_mul_one_div];linarith only [bot,enough]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
