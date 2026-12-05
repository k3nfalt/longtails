import LongTails.Proofs.SeparableLogisticTower.Scales
import LongTails.Proofs.SeparableLogisticNestedLifts.Precision

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
set_option exponentiation.threshold 2048
lemma short_log {s T:ℕ} {d:ℝ} (more:0<s) (big:(10:ℝ)^(400*s)≤d) (tu:(T:ℝ)≤d^(s+3)):
    16*(6+Real.log ((T:ℝ)+1))≤2*d:=by
  have Y:=Scale.fromCost more big
  have order:power s≤d:=Y.tall.trans Y.order
  have large:(10:ℝ)^200≤d:=(power_big more).trans order
  have dp:1≤d:=by linarith only [large]
  obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero more.ne'
  have mem:10^9*(12*(4+4*(s:ℝ)))^2≤d:=by rw [eq] at order ⊢;push_cast;exact (memory j).trans order
  have sq:=Real.sq_sqrt (zero_le_one.trans dp)
  have sp:=Real.sqrt_pos.mpr (zero_lt_one.trans_le dp)
  have g:32*((s:ℝ)+3)≤Real.sqrt d:=by
    by_contra! bad
    have x:=sq_lt_sq' (show -(32*((s:ℝ)+3))<Real.sqrt d by linarith only [sp,Nat.cast_nonneg (α:=ℝ) s]) bad
    nlinarith only [sq,mem,x,Nat.cast_nonneg (α:=ℝ) s,sq_nonneg (s:ℝ)]
  have L:Real.log d≤2*Real.sqrt d:=by
    have id:Real.log d=2*Real.log (Real.sqrt d):=by conv_lhs=>rw [←sq,Real.log_pow]; norm_num
    linarith only [id,Real.log_le_sub_one_of_pos sp]
  have span:(T:ℝ)+1≤2*d^(s+3):=by linarith only [tu,one_le_pow₀ (n:=s+3) dp]
  have q:=Real.log_le_log (by positivity : 0<(T:ℝ)+1) span
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans_le dp).ne'),Real.log_pow] at q
  push_cast at q
  nlinarith only [q,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left L (by positivity:0≤(s:ℝ)+3),mul_le_mul_of_nonneg_right g sp.le,sq,large]
lemma moderate {p : Params} {k : ℕ} (hn : k+1=(p.n:ℕ)) (two : 2≤k) {c g B : ℝ} (hc : 100000 ≤ c)
    (hg : 0<g) (gc : c*g^2=1) (hR : 0<p.R) (hγ : p.R*g=p.γ)
    (bp : 0<B) (ep : 0<p.ε) (e0 : p.ε<Real.log 2)
    (T : ℕ) (tp : 0<T) (size:16*(6+Real.log ((T:ℝ)+1))≤2*c)
    (cost : ((p.n:ℝ)*p.ε)*T*(1+2*B*g^2)≤1/1000) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  have npos : 0≤(p.n:ℝ):=by positivity
  have kk : (2:ℝ)≤k:=by exact_mod_cast two
  have cp : 0<c := by linarith
  have gsmall : g^2≤1/8 := by
    nlinarith only [gc,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have e6 : Real.exp 6 ≤ 729 := by
    have ev : Real.exp 6 = (Real.exp 1)^6 := by convert Real.exp_nat_mul 1 6 using 1; norm_num
    rw [ev]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 6).trans_eq (by norm_num)
  have e2 : Real.exp 2 ≤ 729 := (Real.exp_le_exp.mpr (by norm_num)).trans e6
  have t0:0≤(T:ℝ):=Nat.cast_nonneg _
  have T1:1≤(T:ℝ):=by exact_mod_cast (show 1≤T by omega)
  have factor:1≤1+2*B*g^2:=by linarith only [mul_nonneg bp.le (sq_nonneg g)]
  have total:((p.n:ℝ)*p.ε)*T≤1/1000:=(le_mul_of_one_le_right (mul_nonneg (mul_nonneg npos ep.le) t0) factor).trans cost
  have adverse : 1≤(k:ℝ)*(1-2*g^2):=by nlinarith only [mul_le_mul_of_nonneg_right kk (by linarith only [gsmall] : 0≤1-2*g^2),gsmall]
  apply boundedCurvature (k:=k) (H:=B) (g:=g) two hn hg adverse hR hγ bp le_rfl ep e0 T
  · nlinarith only [mul_le_mul_of_nonneg_right size (sq_nonneg g),gc,kk]
  · have v:2+(T:ℝ)*Real.exp 2≤731*(T:ℝ):=by linarith only [mul_le_mul_of_nonneg_left e2 t0,T1]
    nlinarith only [mul_le_mul_of_nonneg_left v (mul_nonneg npos ep.le),total]
  · have m:1+(T:ℝ)*(Real.exp 6-1)≤730*(T:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left e6 t0,T1]
    let F:=1+2*B*g^2
    have x : 1≤(T:ℝ)*F:=one_le_mul_of_one_le_of_one_le T1 factor
    have u:1+F*(1+(T:ℝ)*(Real.exp 6-1))≤731*((T:ℝ)*F):=by
      nlinarith only [mul_le_mul_of_nonneg_left m (zero_le_one.trans factor),x]
    change ((p.n:ℝ)*p.ε)*T*F≤1/1000 at cost
    change (p.n:ℝ)*p.ε*(1+F*(1+(T:ℝ)*(Real.exp 6-1)))<1
    nlinarith only [mul_le_mul_of_nonneg_left u (mul_nonneg npos ep.le),cost]


end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
set_option exponentiation.threshold 2048
lemma heat_charge {d g B:ℝ} {m:ℕ} (dp:1≤d) (fee:d*g^2=1)
    (small:B≤ThermalResolution.heat (d^(m+1))):
    1+2*B*g^2≤100*((m:ℝ)+1)*d^m*(1+Real.log d):=by
  have lg:=Real.log_nonneg dp
  have pow:=one_le_pow₀ (n:=m) dp
  have nn:=Nat.cast_nonneg (α:=ℝ) m
  have law:d^(m+1)*g^2=d^m:=by rw [pow_succ,mul_assoc,fee,mul_one]
  have line:=mul_le_mul_of_nonneg_right small (sq_nonneg g)
  simp only [ThermalResolution.heat,Real.log_pow,Nat.cast_succ] at line
  have fix:d^(m+1)*(16+8*(((m:ℝ)+1)*Real.log d))*g^2=d^m*(16+8*(((m:ℝ)+1)*Real.log d)):=by rw [←law];ring
  rw [fix] at line
  nlinarith only [line,pow,mul_nonneg (zero_le_one.trans pow) lg,mul_nonneg (zero_le_one.trans pow) nn,mul_nonneg (mul_nonneg nn (zero_le_one.trans pow)) lg]

lemma heat_scale {x:ℝ} (large:100000≤x):
    ThermalResolution.heat (100000*x)≤200000*ThermalResolution.heat x:=by
  have xp:0<x:=by linarith only [large]
  have log:=Real.log_le_log (by norm_num:(0:ℝ)<100000) large
  dsimp only [ThermalResolution.heat]
  rw [Real.log_mul (by norm_num) xp.ne']
  nlinarith only [mul_le_mul_of_nonneg_left log xp.le,xp]

lemma larger_charge {d g B:ℝ} {m:ℕ} (dp:100000≤d) (fee:d*g^2=1)
    (small:B≤ThermalResolution.heat (100000*d^(m+1))):
    1+2*B*g^2≤20000000*((m:ℝ)+1)*d^m*(1+Real.log d):=by
  have one:1≤d:=by linarith only [dp]
  have big:100000≤d^(m+1):=dp.trans (by simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤m+1 by omega))
  have adj:B/200000≤ThermalResolution.heat (d^(m+1)):=by
    rw [div_le_iff₀ (by norm_num)];linarith only [small.trans (heat_scale big)]
  linarith only [heat_charge one fee adj]

lemma all_steps {p:Params} {s:ℕ} (sp:0<s) (hn:(p.n:ℕ)=5+2*s) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    (below:p.ε<Real.log 2) {d:ℝ} (geom:(p.R/p.γ)^2=d) (big:(10:ℝ)^(400*s)≤d)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T)
    (time:(T:ℝ)<d^(s+3)/(10:ℝ)^(100*s*(s+5)+24))
    (trade:((p.n:ℝ)*p.ε*T)*(((3+2*s:ℕ):ℝ)+1)*d^(3+2*s)*(1+Real.log d)≤1/10^12):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  let m:=3+2*s
  have ppos:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have bp:0<B:=by dsimp only [B];positivity
  have back:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];field_simp
  have gr:p.R*g=p.γ:=by dsimp only [g];field_simp
  have Fee:d*g^2=1:=by rw [←geom];dsimp only [g];field_simp
  have Y:=Scale.fromCost sp big
  have dp:1≤d:=by linarith only [Y.large,Y.order]
  have dpos:=zero_lt_one.trans_le dp
  have lg:=Real.log_nonneg dp
  have limit:(T:ℝ)≤d^(s+3):=time.le.trans (div_le_self (pow_nonneg dpos.le _) (one_le_pow₀ (by norm_num : (1:ℝ)≤10)))
  have t1:1≤(T:ℝ):=by exact_mod_cast tp
  have k1:1≤(m:ℝ)+1:=by linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have cash:0≤(p.n:ℝ)*p.ε:=mul_nonneg ppos.le ep.le
  change ((p.n:ℝ)*p.ε*T)*((m:ℝ)+1)*d^m*(1+Real.log d)≤1/10^12 at trade
  have risk:(p.n:ℝ)*p.ε<1/(16384*d^(2+2*s)):=by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (pow_pos dpos _))).mpr
    have k:2+2*s≤m:=by dsimp only [m];omega
    have h₁:=le_mul_of_one_le_right cash t1
    have h₂:=le_mul_of_one_le_right (mul_nonneg cash (Nat.cast_nonneg T)) k1
    have h₃:=mul_le_mul (h₁.trans h₂) (pow_le_pow_right₀ dp k) (pow_nonneg dpos.le _) (mul_nonneg (mul_nonneg cash (Nat.cast_nonneg T)) (zero_le_one.trans k1))
    have h₄:=le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg cash (Nat.cast_nonneg T)) (zero_le_one.trans k1)) (pow_nonneg dpos.le m)) (show 1≤1+Real.log d by linarith only [lg])
    nlinarith only [h₃.trans (h₄.trans trade)]
  rw [←back]
  by_cases hot:ThermalResolution.heat (100000*d^(4+2*s))≤B
  · exact high sp hn big (div_pos gp rp) rp gr Fee risk hot T time
  · have low:B≤ThermalResolution.heat (100000*d^(m+1)):=by rw [show m+1=4+2*s by dsimp only [m];omega];exact (not_le.mp hot).le
    apply moderate (k:=4+2*s) (by omega) (by omega) (by linarith only [Y.large,Y.order]:100000≤d)
      (div_pos gp rp) Fee rp gr bp ep below T tp (short_log sp big limit)
    have u:=mul_le_mul_of_nonneg_left (larger_charge (by linarith only [Y.large,Y.order]) Fee low) (mul_nonneg cash (Nat.cast_nonneg T))
    nlinarith only [u,trade]
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
