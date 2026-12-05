import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.IntervalComparison
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ShallowExecution

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution CalendarDepth
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
lemma realIntervalBill {Z P:ℝ} (zp:0<Z) (one:1≤Real.log Z) (pp:0<P) (rich:2*((2:ℝ)^110)^600≤Z)
    (fund:(Z/2)^(67/15:ℝ)≤P^3*(Real.log Z)^2) (cap:P≤(Z/2)^(3/2:ℝ)):
    let A:=sized Z P
    let F:ℝ:=2^95*A^440
    2^110≤A ∧ A^550≤Z ∧ Z≤4*A^600 ∧ P≤2^82*A^894 ∧
    F≤Z ∧ (2:ℝ)^26*(F/Real.sqrt P)*(Z*Real.sqrt Z)/P≤2^564*Real.log Z:=by
  let s:=(Z/2)^(1/600:ℝ)
  have zz:0<Z/2:=by positivity
  have sp:0<s:=Real.rpow_pos_of_pos zz _
  have factor j:s^j=(Z/2)^((1/600:ℝ)*(j:ℕ)):=by
    dsimp only [s];rw [←Real.rpow_natCast,←Real.rpow_mul zz.le]
  have six:s^600=Z/2:=by rw [factor];norm_num
  have eq:2*s^600=Z:=by linarith only [six]
  have big:(2:ℝ)^110≤s:=by
    by_contra! bad
    have h:=pow_lt_pow_left₀ bad sp.le (by decide:600≠0)
    rw [six] at h
    exact (not_lt_of_ge ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((mul_comm _ _).le.trans rich))) h
  have hundred:=factor 2680
  have nine:=factor 900
  norm_num at hundred nine
  have old:=intervalBill big pp one (hundred ▸ fund) (nine ▸ cap)
  dsimp only at old;rw [eq] at old
  exact old

private lemma threeCosts {U a b R:ℝ} (u:U≤2^35*(1+a+b)+1) (one:1≤R) (aa:a≤R) (bb:b≤R):U≤2^40*R:=by linarith
lemma shallowCash {U B T:ℕ} {P u n h g ε Z J:ℝ} {K:ℕ}
    (up:0<u) (hp:0<h) (gp:0<g) (ep:0<ε) (Z1:1≤Z) (j1:1≤J)
    (near:P≤2*u) (kk:K≤169) (scale:g≤J*h)
    (upper:(U:ℝ)≤2^35*(1+n*P+P/(h*ε))+1)
    (sample:n*P≤(2:ℝ)^18000*((B:ℝ)+1))
    (fund:u/(g*ε)/8/(2^K*Z^4868)≤(T:ℝ)+1):
    (U:ℝ)≤(2:ℝ)^18040*J*Z^4868*(((max T B:ℕ):ℝ)+1):=by
  let M:ℝ:=(max T B:ℕ)+1
  have a: (T:ℝ)+1≤M:=add_le_add ((Nat.cast_le (α:=ℝ)).mpr (le_max_left ..)) le_rfl
  have b: (B:ℝ)+1≤M:=add_le_add ((Nat.cast_le (α:=ℝ)).mpr (le_max_right ..)) le_rfl
  have M1:1≤M:=by dsimp only [M];linarith only [Nat.cast_nonneg (α:=ℝ) (max T B)]
  have z0:=zero_lt_one.trans_le Z1
  have zf:1≤Z^4868:=one_le_pow₀ Z1
  have jj:=zero_lt_one.trans_le j1
  have gm:0<g*ε:=mul_pos gp ep
  have hm:0<h*ε:=mul_pos hp ep
  have u0:0<u/(g*ε):=div_pos up gm
  have vs:P/(h*ε)≤2*J*(u/(g*ε)):=by
    rw [div_le_iff₀ hm]
    have gu:u/(g*ε)*(g*ε)=u:=div_mul_cancel₀ _ gm.ne'
    have k:=mul_le_mul_of_nonneg_right scale (show 0≤2*ε*(u/(g*ε)) by positivity)
    nlinarith only [gu,near,k]
  have paid:=((div_le_iff₀ (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) _) (pow_pos z0 4868))).mp (fund.trans a))
  have step:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) kk)
    (show 0≤M*Z^4868 by positivity)
  have loc:u/(g*ε)≤(2:ℝ)^172*(M*Z^4868):=by linarith only [step,paid]
  let L:=J*Z^4868*M
  have grow:M≤L:=by dsimp only [L];exact le_mul_of_one_le_left (zero_le_one.trans M1) (one_le_mul_of_one_le_of_one_le j1 zf)
  have C1:1≤(2:ℝ)^18000*L:=(M1.trans grow).trans (le_mul_of_one_le_left (zero_le_one.trans (M1.trans grow)) (one_le_pow₀ (by norm_num)))
  have C2:n*P≤(2:ℝ)^18000*L:=sample.trans (mul_le_mul_of_nonneg_left (b.trans grow) (by positivity))
  have C3:P/(h*ε)≤(2:ℝ)^18000*L:=by
    have raw:=vs.trans (mul_le_mul_of_nonneg_left loc (by positivity))
    have adj:(2:ℝ)^173≤2^18000:=pow_le_pow_right₀ (by norm_num) (by decide)
    refine (?_:P/(h*ε)≤2^173*L).trans (mul_le_mul_of_nonneg_right adj (zero_le_one.trans (M1.trans grow)))
    dsimp only [L];nlinarith only [raw]
  let R:ℝ:=2^18000*L
  change 1≤R at C1
  change n*P≤R at C2
  change P/(h*ε)≤R at C3
  have total':(U:ℝ)≤2^40*R:=threeCosts upper C1 C2 C3
  have total:(U:ℝ)≤2^40*(2^18000*L):=total'
  rw [←mul_assoc,←pow_add] at total
  convert total using 1
  dsimp only [L,M];ac_rfl
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
local notation "B(" p ")"=> OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
local notation "U(" p ")"=> OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
lemma shallowInterval {p:Params} {z Z P:ℝ} (lz:z=Real.log (p.n:ℝ)) (eq:Z=min z (-Real.log p.ε/3))
    (win:10000000000≤Z ∧ 8589934592*Z≤P ∧ P≤2*Z^4 ∧ 2*z≤ -Real.log p.ε ∧ -Real.log p.ε≤6*z)
    (rich:2*((2:ℝ)^110)^600≤Z) (fund:(Z/2)^(67/15:ℝ)≤P^3*(Real.log Z)^2)
    (cap:P≤(Z/2)^(3/2:ℝ)) (ex:P=(p.R/p.γ)^2) (ep:0<p.ε) (he:p.ε<Real.log 2)
    (rp:0<p.R) (yp:0<p.γ) (non:Nonempty (Instance p)) {η:ℝ} (step:0<η):
    let K:ℕ:=if 3*z≤ -Real.log p.ε then 24 else 169
    let u:=P-4*(2^95*(sized Z P)^440)
    let T:=⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*Z^4868)⌋₊
    (∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0)) ∧
    (U(p):ℝ)≤(2:ℝ)^18040*(2^25*(P+4)^5*Z^(4*2^564:ℝ))*Z^4868*(((max T (B(p)):ℕ):ℝ)+1):=by
  intro K u T
  let F:ℝ:=2^95*(sized Z P)^440
  let J:ℝ:=2^25*(P+4)^5*Z^(4*2^564:ℝ)
  have z0:=win.1
  have zn:Z≤z:=eq ▸ min_le_left ..
  have z1:1≤Z:=by linarith only [z0]
  have zp:=zero_lt_one.trans_le z1
  have c64:64≤P:=by linarith only [z0,win.2.1]
  have pp:0<P:=by linarith only [c64]
  have l1:1≤Real.log Z:=by rw [Real.le_log_iff_exp_le zp];linarith only [z0,Real.exp_one_lt_d9]
  rcases realIntervalBill zp l1 pp rich fund cap with ⟨ab,alo,ahi,top,fee,exponent⟩
  change F≤Z at fee
  have fpos:0<F:=mul_pos (by norm_num) (pow_pos (by linarith only [ab]:0<sized Z P) _)
  have dmin:16≤4*F:=by dsimp only [F];nlinarith only [one_le_pow₀ (n:=440) (by linarith only [ab]:1≤sized Z P)]
  have dmax:256*(4*F)≤P:=by linarith only [fee,win.2.1,zp.le]
  have up:0<u:=by change 0<P-4*F;linarith only [dmin,dmax]
  have near:P≤2*u:=by change P≤2*(P-4*F);linarith only [dmin,dmax]
  have kcap:K≤169:=by dsimp only [K];split <;> decide
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have hp:0<scale (p.n:ℝ) P p.ε:=mul_pos (pow_pos (by norm_num) _) (zero_lt_one.trans_le n1)
  have gp:0<scale (p.n:ℝ) u p.ε:=mul_pos (pow_pos (by norm_num) _) (zero_lt_one.trans_le n1)
  obtain ⟨aux,cover,acc⟩:=CutBudgetComparison.auxiliaryWindow lz eq win.1 win.2.1 win.2.2.1 win.2.2.2.1 win.2.2.2.2 ep
  have oldSample:=CutBudgetComparison.sampleInputs lz ex (z0.trans zn) c64 ep rp yp acc
  have en:(Real.exp (2^26*(4*F/Real.sqrt P)*(Z*Real.sqrt Z)/P))≤Z^(4*2^564:ℝ):=by
    rw [Real.rpow_def_of_pos zp];apply Real.exp_le_exp.mpr
    dsimp only [F]
    convert mul_le_mul_of_nonneg_left exponent (by norm_num:(0:ℝ)≤4) using 1 <;> ring
  have scaled:=CutCalendarTransfer.physical aux n1 cover win.2.1 dmin dmax (le_of_eq (div_mul_cancel₀ (4*F) (Real.sqrt_pos.mpr pp).ne').symm)
  have cmp:scale (p.n:ℝ) u p.ε≤J*scale (p.n:ℝ) P p.ε:=scaled.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left en (by positivity)) hp.le)
  have emin:1≤Z^(4*2^564:ℝ):=Real.one_le_rpow z1 (by positivity)
  have J1:1≤J:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith only [c64]:1≤P+4))) emin
  have topU:=((Nat.cast_le (α:=ℝ)).mpr (CutBudgetComparison.upper (p:=p) P ex)).trans (Nat.ceil_lt_add_one (by positivity)).le
  exact ⟨shallowHard lz eq win ab alo ahi top ex ep he rp yp non step le_rfl,
    shallowCash up hp gp ep z1 J1 near kcap cmp topU oldSample (Nat.lt_floor_add_one _).le⟩
end
end LogisticRenewal.PilotLedger.Snapshot
