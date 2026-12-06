import LongTails.Proofs.SeparableLogisticOneLink.FixedPoint
import LongTails.Proofs.SeparableLogisticOneLink.Replay

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
noncomputable section

lemma heatUpper {c j:ℝ} (c0:(10:ℝ)^110≤c) (j0:1000≤j) (jc:10^9*j≤c) (D:Design c j):
    ThermalResolution.heat (resolution D.N j)≤10^152*c^2*j*(1+Real.log c):=by
  let Q:=resolution (D.N:ℝ) j
  have cp:0<c:=by linarith only [c0]
  have c1:1≤c:=by linarith only [c0]
  have np:0<(D.N:ℝ):=by linarith only [D.hw.size]
  have jp:0<j:=by linarith only [j0]
  have q0:0<Q:=by dsimp [Q,resolution];positivity
  have le:Q≤10^150*c^2*j:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le D.hn 2) (by positivity)) jp.le
  have c2:(10:ℝ)^150≤c^2:=by
    have a:=pow_le_pow_left₀ (show 0≤(10:ℝ)^110 by positivity) c0 2
    norm_num at a ⊢;linarith only [a]
  have q6:Q≤c^6:=le.trans <| calc
    _≤c^2*c^2*c:=mul_le_mul (mul_le_mul_of_nonneg_right c2 (sq_nonneg c)) (by linarith only [jc,jp]) jp.le (by positivity)
    _=c^5:=by ring
    _≤c^6:=pow_le_pow_right₀ c1 (by decide)
  have log:=Real.log_le_log q0 q6
  rw [Real.log_pow] at log
  have f:16+8*Real.log Q≤100*(1+Real.log c):=by norm_num at log;linarith only [log,Real.log_nonneg c1]
  have eq:ThermalResolution.heat Q=Q*(16+8*Real.log Q):=rfl
  change ThermalResolution.heat Q≤_
  rw [eq]
  calc _≤Q*(100*(1+Real.log c)):=mul_le_mul_of_nonneg_left f q0.le
       _≤(10^150*c^2*j)*(100*(1+Real.log c)):=mul_le_mul_of_nonneg_right le (by positivity [Real.log_nonneg c1])
       _=_:=by ring

lemma moderate {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    (small:p.ε<Real.log 2) {c j:ℝ} (eqc:c=(p.R/p.γ)^2)
    (c0:(10:ℝ)^110≤c) (j0:1000≤j) (jc:10^9*j≤c) (D:Design c j) (η:ℝ) (rate:0<η)
    (T:ℕ) (tp:0<T) (cap:(T:ℝ)≤j*c^2/10^22)
    (res:p.ε*c^3*j^2*(1+Real.log c)≤1/10^160)
    (cold:η*p.R^2/(p.n:ℝ)≤ThermalResolution.heat (resolution D.N j)):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  let L:=1+Real.log c
  have jp:0<j:=by linarith only [j0]
  have j1:1≤j:=by linarith only [j0]
  have cp:0<c:=by linarith only [c0]
  have c1:1≤c:=by linarith only [c0]
  have l1:1≤L:=by dsimp [L];linarith only [Real.log_nonneg c1]
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have bp:0<B:=by dsimp [B];rw [rn];positivity
  have step:B*(p.n:ℝ)/p.R^2=η:=by dsimp [B];rw [rn];field_simp
  have fee:c*g^2=1:=by rw [eqc];dsimp [g];field_simp
  have gam:p.R*g=p.γ:=by dsimp [g];field_simp
  have t3:(T:ℝ)≤c^3:=cap.trans <| calc
    _≤j*c^2:=div_le_self (by positivity) (by norm_num)
    _≤c*c^2:=mul_le_mul_of_nonneg_right (by linarith only [jc,jp]) (sq_nonneg c)
    _=_:=by ring
  rw [←step]
  apply fiveAtStep hn (by linarith only [c0] : 100000≤c) (div_pos gp rp) fee rp gam bp ep small T tp t3
  let F:=c*j*L
  have f1:1≤F:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c1 j1) l1
  have pr:B*g^2≤10^152*F:=calc
    _≤(10^152*c^2*j*L)*g^2:=mul_le_mul_of_nonneg_right (cold.trans (heatUpper c0 j0 jc D)) (sq_nonneg g)
    _=10^152*F*(c*g^2):=by dsimp only [F];ring
    _=_:=by rw [fee,mul_one]
  have slope:1+2*B*g^2≤10^153*F:=by nlinarith only [f1,pr]
  have u:=mul_le_mul (mul_le_mul_of_nonneg_right cap ep.le) slope (by positivity : 0≤1+2*B*g^2) (by positivity : 0≤j*c^2/10^22*p.ε)
  dsimp only [F,L] at u
  nlinarith only [u,res]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (step stoppedStep stopped_of_miss)
open SeparableLogisticTrajectory (point)
open OneLinkMotion (multiplierIndex)
open SeparableLogisticThreeSampleTime (epochs pairs)
open scoped RealInnerProductSpace
noncomputable section
lemma physicalTrace {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    {c j:ℝ} (eqc:c=(p.R/p.γ)^2) (D:Design c j) (η:ℝ)
    (hot:ThermalResolution.heat (resolution D.N j)≤η*p.R^2/(p.n:ℝ)):
    let B:=η*p.R^2/(p.n:ℝ)
    let e:=OneLinkGram.index hn
    ∃(x:X D.δ D.N j)(I:Instance p)(y:Fin p.n→Point p),
      Matches x D.r c B (multiplierIndex D.N j) D.burn ∧
      (∀l,LongTails.Setups.SeparableLogisticLossGD.signed I.val l=p.R • y l) ∧
      (∀a i,⟪y (e a),y (e i)⟫=matrix D.δ D.r D.N j c x a i) ∧
      ∀(t:ℕ)(i:Fin 5),⟪point y B (t+1),y (e i)⟫=⟪point y B t,y (e i)⟫+
        ∑a:Fin 5,Real.sigmoid (-(B*⟪point y B t,y (e a)⟫))*matrix D.δ D.r D.N j c x a i:=by
  let B:=η*p.R^2/(p.n:ℝ)
  let m:=multiplierIndex D.N j
  obtain ⟨x,fix⟩:=fixed (m:=m) D.hw hot D.high
  have M:Matches x D.r c B m D.burn:=fix
  let w:=physical D.δ D.r D.N j x
  let f:=Shooting.projected D.δ D.r x
  let L:=multiplier D.δ D.r D.N j c x
  let v:=slope D.N j x
  let u:=-2+17*v/8
  let rows:=OneLinkGram.row f L w.Kx v u w.h
  let e:=OneLinkGram.index hn
  let I:=OneLinkGram.data hn f L w.Kx v u w.h
  let y:Fin p.n→Point p:=fun i=>OneLinkGram.embed hn (rows (e.symm i))
  let g:=p.γ/p.R
  have gp0:0<g:=div_pos gp rp
  have actual:p.R*g=p.γ:=by dsimp [g];field_simp
  have fee:c*g^2=1:=by rw [eqc];dsimp [g];field_simp
  have geom:margin I=p.γ ∧ radius I=p.R:=dataset D.hw x hn gp0 rp actual fee
  let G:=matrix D.δ D.r D.N j c x
  obtain ⟨kp,ku,_,_,_,_,lp,mp,_,_,_,sp,_,_,_⟩:=room D.hw x
  have eq (a i:Fin 5):⟪y (e a),y (e i)⟫=G a i:=by
    dsimp only [y];rw [e.symm_apply_apply,e.symm_apply_apply,LinearIsometry.inner_map_map]
    rw [OneLinkGram.rowGram f kp.le (ku.trans_lt (by norm_num)) lp.le]
    change _*inner ℝ _ _+_+_=_*subentry f a i+_+_
    rw [entry_eq f mp.le sp.le a i]
  refine ⟨x,⟨I,geom⟩,y,M,fun _=>rfl,eq,?_⟩
  intro t i
  dsimp only [point]
  rw [inner_add_left,sum_inner]
  simp only [real_inner_smul_left]
  rw [←e.sum_comp (fun l=>Real.sigmoid (-(B*⟪point y B t,y l⟫))*⟪y l,y (e i)⟫)]
  simp only [eq]
  rfl

lemma highAtStep {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    {c j:ℝ} (eqc:c=(p.R/p.γ)^2) (D:Design c j) (wide:(10:ℝ)^15≤j) (η:ℝ)
    (hot:ThermalResolution.heat (resolution D.N j)≤η*p.R^2/(p.n:ℝ))
    (gap:5*p.ε<1/resolution D.N j) (T:ℕ) (cap:(T:ℝ)≤j*c^2/10^22):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let B:=η*p.R^2/(p.n:ℝ)
  let e:=OneLinkGram.index hn
  obtain ⟨x,I,y,M,sy,_,step'⟩:=physicalTrace hn rp gp eqc D η hot
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have stepEq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  let real:ℕ→Fin 5→ℝ:=fun t i=>⟪point y B t,y (e i)⟫
  have clock:=sigmoidTrace D x wide hot M real (fun i=>by simp [real,point]) (fun t _=>step' t) gap
  have till:T<OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j):=Nat.cast_lt.mp (cap.trans_lt D.length)
  have raw (t:ℕ) (ht:t≤T):p.ε<loss I.val ((step I.val η)^[t] 0):=by
    obtain ⟨i,ht'⟩:=clock t (ht.trans_lt till)
    have bound:=SeparableLogisticActiveData.row_loss I.val ((B/p.R) • point y B t) (e i)
    rw [SeparableLogisticNormalization.score_scaled I.val y rp.ne' sy B] at bound
    rw [←stepEq,SeparableLogisticNormalization.path_scaled I.val y rp.ne' sy]
    change Real.sigmoid (-(B*real t i))/(p.n:ℝ)≤_ at bound
    rw [rn] at bound
    linarith only [ht',bound]
  refine ⟨I,?_⟩
  intro t ht
  rw [stopped_of_miss I.val η t (fun i hi=>raw i (hi.le.trans ht))]
  exact raw t ht

lemma allStep {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    (small:p.ε<Real.log 2) {c j:ℝ} (eqc:c=(p.R/p.γ)^2)
    (big:(10:ℝ)^110≤c) (wide:(10:ℝ)^15≤j) (fit:10^9*j≤c)
    (precision:p.ε*c^3*j^2*(1+Real.log c)≤1/10^160)
    (η:ℝ) (rate:0<η) (T:ℕ) (tp:0<T) (cap:(T:ℝ)≤j*c^2/10^22):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  have j0:1000≤j:=by linarith only [wide]
  have jp:0<j:=by linarith only [j0]
  have cp:0<c:=by linarith only [big]
  obtain ⟨D⟩:=design big j0 fit
  by_cases cold:η*p.R^2/(p.n:ℝ)≤ThermalResolution.heat (resolution D.N j)
  · exact moderate hn rp gp ep small eqc big j0 fit D η rate T tp cap precision cold
  have gap:5*p.ε<1/resolution D.N j:=by
    have np:0<(D.N:ℝ):=by exact_mod_cast (show (0:ℤ)<D.N by linarith only [D.ni])
    have qpos:0<resolution D.N j:=by dsimp [resolution];positivity
    have h:0≤Real.log c:=Real.log_nonneg (by linarith only [big])
    have j1:1≤j:=by linarith only [wide]
    have c1:1≤c:=by linarith only [big]
    have prod:=mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c1 j1) (by linarith only [h]:1≤1+Real.log c)) (mul_nonneg (mul_nonneg ep.le (sq_nonneg c)) jp.le)
    have le:p.ε*c^2*j≤1/10^160:=by nlinarith only [prod,precision]
    have sub:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le D.hn 2) (by positivity:(0:ℝ)≤10^150)) jp.le
    rw [lt_div_iff₀ qpos]
    dsimp only [resolution]
    nlinarith only [mul_le_mul_of_nonneg_left sub ep.le,le]
  exact highAtStep hn rp gp eqc D wide η (le_of_not_ge cold) gap T cap
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
