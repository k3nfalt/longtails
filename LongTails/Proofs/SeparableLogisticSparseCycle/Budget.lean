import LongTails.Proofs.SeparableLogisticSparseCycle.Temperature
import LongTails.Proofs.SeparableLogisticSparseCycle.Schedule
import Mathlib.Data.Nat.Choose.Bounds

open Real
namespace LongTails.Proofs.SeparableLogisticSparseCycle
noncomputable def helpers (n:ℕ)(c:ℝ):ℕ:=
  ⌈max (512-(c-(n:ℝ))) ((sqrt ((c-n)^2+24576*n)-(c-n))/2)/3⌉₊

lemma helperCost {n:ℕ}{c:ℝ}(nn:0<n):
    let m:=helpers n c
    let r:=n-3*m
    2≤r → 0 < m ∧ 512≤c-(r:ℝ) ∧ 2048*(n:ℝ)≤(m:ℝ)*(c-r):=by
  intro m r rr
  have np:0<(n:ℝ):=by exact_mod_cast nn
  let a:=c-(n:ℝ)
  let z:=sqrt (a^2+24576*n)
  let u:=(z-a)/2
  have zq:z^2=a^2+24576*n:=Real.sq_sqrt (by positivity)
  have zp:0≤z:=Real.sqrt_nonneg _
  have zu:a<z:=by by_contra! h;nlinarith only [mul_self_le_mul_self zp h,zq,np]
  have zl:-a<z:=by by_contra! h;nlinarith only [mul_self_le_mul_self zp h,zq,np]
  have up:0<u:=by dsimp only [u];linarith only [zu]
  have ua:0<u+a:=by dsimp only [u];linarith only [zl]
  have uq:u*(u+a)=6144*n:=by dsimp only [u];nlinarith only [zq]
  have money:max (512+(n:ℝ)-c) u/3 ≤ (m:ℝ):=by rw [show 512+(n:ℝ)-c=512-(c-(n:ℝ)) by ring];exact Nat.le_ceil _
  have ml:u≤3*(m:ℝ):=by linarith only [money,le_max_right (512+(n:ℝ)-c) u]
  have msl:512+(n:ℝ)-c≤3*(m:ℝ):=by linarith only [money,le_max_left (512+(n:ℝ)-c) u]
  have N:n=r+3*m:=by dsimp only [r] at rr ⊢;omega
  have eq:(n:ℝ)=(r:ℝ)+3*(m:ℝ):=by exact_mod_cast N
  have bound:=mul_le_mul ml (show u+a≤3*(m:ℝ)+a by linarith only [ml]) ua.le (show 0≤3*(m:ℝ) by positivity)
  have mp:0<(m:ℝ):=by linarith only [ml,up]
  refine ⟨by exact_mod_cast mp,by linarith only [eq,msl],?_⟩
  dsimp only [a] at bound uq
  nlinarith only [bound,uq,congrArg (fun x:ℝ=>x*(m:ℝ)) eq]

lemma helperHigh {n:ℕ}{c:ℝ}(nn:0<n)(big:(n:ℝ)+512≤c):
    helpers n c ≤ ⌈2048*(n:ℝ)/(c-n)⌉₊:=by
  let a:=c-(n:ℝ)
  have np:0<(n:ℝ):=by exact_mod_cast nn
  have ap:0<a:=by dsimp only [a];linarith only [big]
  have eq:=Real.sq_sqrt (show 0≤a^2+24576*n by positivity)
  let v:=6144*(n:ℝ)/a
  have vp:0<v:=by dsimp only [v];positivity
  have av:a*v=6144*n:=by dsimp only [v];field_simp
  have stop:sqrt (a^2+24576*n)≤a+2*v:=by
    by_contra! bad
    have sh:=mul_self_lt_mul_self (show 0≤a+2*v by positivity) bad
    nlinarith only [eq,sh,av,sq_nonneg v]
  apply Nat.ceil_mono
  change max (512-(c-(n:ℝ))) ((sqrt (a^2+24576*n)-a)/2)/3 ≤ _
  rw [show 512-(c-(n:ℝ))=512+(n:ℝ)-c by ring]
  have vbound:v/3=2048*(n:ℝ)/(c-n):=by dsimp only [v,a];ring
  rw [←vbound]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact max_le (by linarith only [big,vp]) (by linarith only [stop])
end LongTails.Proofs.SeparableLogisticSparseCycle

open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticSparseCycle
lemma degree {p:Params} {r m t k:ℕ} (kr:k ≤ r-1) (ml:0 < m)(rr:2 ≤ r)(N:(p.n:ℕ)=r+3*m)
    (rp:0 < p.R)(gp:0 < p.γ) {c Q:ℝ}(price:(p.R/p.γ)^2=c)
    (slack:512 ≤ c-(r:ℝ))(fit:2048*(r:ℝ) ≤ (m:ℝ)*(c-r))(cash:1024*(max (p.n:ℝ) c)^2 ≤ Q)
    (ep:0 < p.ε)(eu:p.ε < log 2)(risk:(p.n:ℝ)*p.ε*Q^12 ≤ 1)
    (pay:((2*(t:ℝ)+(k:ℝ))*log (32*c/(c-r)))+log 262144 ≤ 2*log Q)
    (T:ℕ)(tq:(T:ℝ)+4 ≤ Q)(tl:T ≤ (t+k).choose k)
    (B:ℝ)(bp:0 < B):
    ∃I:Instance p,∀j ≤ T,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  let : NeZero r:=⟨by omega⟩
  let b:ℝ:=(c-r)/(32*c)
  let f:=b/(r:ℝ)
  let s:=1-((r:ℝ)-1)*f-2*b
  let σ:=c-(r:ℝ)/s
  have r0:(2:ℝ) ≤ r:=by exact_mod_cast rr
  have rpos:0 < (r:ℝ):=by linarith only [r0]
  have nn:(p.n:ℝ)=(r:ℝ)+3*(m:ℝ):=by exact_mod_cast N
  have cp:0 < c:=by linarith only [slack,r0]
  have gap:0<c-(r:ℝ):=by linarith only [slack]
  have bp':0<b:=by dsimp only [b];positivity
  have b32:b≤1/32:=by dsimp only [b];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [r0]
  have fp:0 < f:=by dsimp only [f];positivity
  have rf:(r:ℝ)*f=b:=by dsimp only [f];field_simp
  have cb:32*c*b=c-r:=by dsimp only [b];field_simp
  have mx:1≤max (p.n:ℝ) c:=by linarith only [le_max_right (p.n:ℝ) c,slack,r0]
  have mxc:c≤max (p.n:ℝ) c:=le_max_right ..
  have mxn:(p.n:ℝ)≤max (p.n:ℝ) c:=le_max_left ..
  have mxr:(r:ℝ)≤max (p.n:ℝ) c:=by linarith only [nn,Nat.cast_nonneg (α:=ℝ) m,mxn]
  have squares:max (p.n:ℝ) c≤(max (p.n:ℝ) c)^2:=by nlinarith only [mx,sq_nonneg (max (p.n:ℝ) c-1)]
  have q0:0<Q:=by linarith only [cash,mx,squares]
  have sl:9/10 ≤ s:=by dsimp only [s];nlinarith only [rf,fp,b32]
  have su:s ≤ 1:=by dsimp only [s];nlinarith only [bp',mul_nonneg (show 0 ≤ (r:ℝ)-1 by linarith only [r0]) fp.le]
  have four:(c-r)/2 ≤ σ:=by
    dsimp only [σ]
    suffices h:(r:ℝ)/s≤(c+r)/2 by linarith only [h]
    apply (div_le_iff₀ (by linarith only [sl])).mpr
    have ls:1-3*b ≤ s:=by dsimp only [s];nlinarith only [rf,fp]
    nlinarith only [mul_le_mul_of_nonneg_left ls (show 0≤c+(r:ℝ) by positivity),cb,mul_le_mul_of_nonneg_right (show (r:ℝ)≤c by linarith only [slack]) bp'.le,gap.le]
  have sp:256 ≤ σ:=by linarith only [four,slack]
  have room:1024*(r:ℝ) ≤ m*σ:=by nlinarith only [fit,mul_le_mul_of_nonneg_left four (Nat.cast_nonneg m)]
  have net:=(LongTails.Proofs.SeparableLogisticSparseCycle.Ring.ringNet rr fp.le bp'.le (by linarith only [rf,b32])).1
  let v:Fin r→ℝ:=fun i=>if i=0 then 1/131072 else 0
  have vp(i):0 ≤ v i:=by dsimp [v];split <;> norm_num
  obtain ⟨l,len,good⟩:=LongTails.Proofs.SeparableLogisticSparseCycle.Ring.visits rr fp.le bp'.le (by linarith only [rf,b32]) k kr t v vp
  have small:2*(1/Q^2) ≤ (b^2)^t*b^k*v 0:=by
    have v0:v 0=1/131072:=by simp [v]
    rw [v0]
    have left:0 < 2*(1/Q^2):=by positivity
    have bpos:0 < b:=bp'
    apply (log_le_log_iff left (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),one_div,log_inv,log_pow,
      log_mul (by positivity) (by norm_num),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    rw [show log b= -log (32*c/(c-r)) by dsimp only [b];rw [log_div gap.ne' (by positivity),log_div (by positivity) gap.ne'];ring,show log (1/131072:ℝ)= -log 131072 by simp [one_div]]
    have cst:log 262144=log 2+log 131072:=by rw [←log_mul (by norm_num) (by norm_num)];norm_num
    push_cast
    nlinarith only [pay,cst]
  have tk:(l.take T).length=T:=by simp [List.length_take,tl.trans len]
  have reach:=pivots_take (n:=T) (pivots_mono _ small _ _ good)
  have ap:f ≤ 1:=by dsimp only [f];apply (div_le_one rpos).mpr;linarith only [b32,r0]
  have aff:4 ≤ f*Q:=by
    have rc:(r:ℝ)*c ≤ (max (p.n:ℝ) c)^2:=by simpa only [pow_two] using mul_le_mul mxr mxc cp.le (zero_le_one.trans mx)
    dsimp only [f,b]
    rw [div_div,mul_comm _ Q,←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [rc,cash,mul_le_mul_of_nonneg_left slack q0.le]
  have sq:64*σ ≤ Q:=by dsimp only [σ];linarith only [cash,squares,mxc,cp,show 0 ≤ (r:ℝ)/s by exact div_nonneg rpos.le (by linarith only [sl])]
  simpa only [tk] using allSteps ml rr N rp gp price (LongTails.Proofs.SeparableLogisticSparseCycle.Ring.G f b) net fp ap sl su rfl sp room
    (by linarith only [cash,squares,mx]) aff (by linarith only [cash,squares,mxn]) sq ep eu risk (l.take T) (by simpa only [tk] using tq)
    v vp (by simp [v]) reach B bp
end LongTails.Proofs.SeparableLogisticSparseCycle

open Real LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticSparseCycle
noncomputable def profile (n:ℕ)(c ε:ℝ):ℕ:=
  let m:=helpers n c
  let r:=n-3*m
  let S:=log (1/((n:ℝ)*ε))/12
  let M:=max (n:ℝ) c
  let F:=32*c/(c-r)
  let t:=⌊(S-log (1024*M^2))/(4*(1+log F))⌋₊
  let k:=min (r-1) t
  if 2 ≤ r ∧ 0 < t then (t+k).choose k else 0

lemma hardness {p:Params}(rp:0 < p.R)(gp:0 < p.γ)(ep:0 < p.ε)(eu:p.ε < log 2)(seed:Instance p)
    (η:ℝ)(eta:0 < η):∃I:Instance p,∀j ≤ profile p.n ((p.R/p.γ)^2) p.ε,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let n:ℕ:=p.n
  let c:=(p.R/p.γ)^2
  let m:=helpers n c
  let r:=n-3*m
  let S:=log (1/((n:ℝ)*p.ε))/12
  let M:=max (n:ℝ) c
  let F:=32*c/(c-r)
  let t:=⌊(S-log (1024*M^2))/(4*(1+log F))⌋₊
  let k:=min (r-1) t
  let T:=(t+k).choose k
  change ∃I:Instance p,∀j ≤ (if 2 ≤ r ∧ 0 < t then T else 0),p.ε < _
  by_cases ok:2 ≤ r ∧ 0 < t
  case neg => rw [ite_eq_right ok];exact ⟨seed,fun j hj=>by obtain rfl:=Nat.eq_zero_of_le_zero hj;simpa [loss_zero] using eu⟩
  rw [ite_eq_left ok]
  obtain ⟨rr,tp⟩:=ok
  let Q:=exp S
  have q0:0 < Q:=exp_pos _
  have n0:0 < (n:ℝ):=by exact_mod_cast p.n.pos
  obtain ⟨ml,slack,fit⟩:=helperCost (c:=c) (n:=n) p.n.pos rr
  have r0:(2:ℝ)≤r:=by exact_mod_cast rr
  have cp:0<c:=by linarith only [slack,r0]
  have gap:0<c-(r:ℝ):=by linarith only [slack]
  have F1:1≤F:=(one_le_div gap).mpr (by linarith only [cp,r0])
  have lf:=log_nonneg F1
  have M1:1≤M:=by dsimp only [M];linarith only [le_max_right (n:ℝ) c,slack,r0]
  have M2:1≤M^2:=one_le_pow₀ M1
  have logM:10*log 2 ≤ log (1024*M^2):=by
    have v:=log_le_log (by norm_num:0<(1024:ℝ)) (show 1024≤1024*M^2 by linarith only [M2])
    rw [show (1024:ℝ)=2^10 by norm_num,log_pow] at v
    norm_num at v;exact v
  have pos:0<4*(1+log F):=by linarith only [lf]
  have start:1≤(S-log (1024*M^2))/(4*(1+log F)):=Nat.floor_pos.mp tp
  have start':= (le_div_iff₀ pos).mp start
  have ts:(t:ℝ)*(4*(1+log F))≤S-log (1024*M^2):=(le_div_iff₀ pos).mp (Nat.floor_le (zero_le_one.trans start))
  have cash:1024*M^2≤Q:=(log_le_iff_le_exp (by positivity)).mp (by linarith only [start',pos])
  have N:n=r+3*m:=by dsimp [r] at rr ⊢;omega
  have rn:(r:ℝ)≤n:=by exact_mod_cast (show r≤n by omega)
  have room:2048*(r:ℝ)≤(m:ℝ)*(c-r):=by linarith only [fit,rn]
  have lq:log Q=S:=log_exp _
  have risk:(n:ℝ)*p.ε*Q^12 ≤ 1:=by
    rw [show Q=exp S by rfl,←Real.exp_nat_mul, Nat.cast_ofNat,show (12:ℝ)*S=log (1/((n:ℝ)*p.ε)) by dsimp [S];ring,exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  have kt:(k:ℝ) ≤ t:=by exact_mod_cast min_le_right (r-1) t
  have pay:(2*(t:ℝ)+(k:ℝ))*log F+log 262144≤2*log Q:=by
    rw [lq,show (262144:ℝ)=2^18 by norm_num,log_pow];push_cast
    nlinarith only [ts,logM,lf,log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) t,mul_le_mul_of_nonneg_right kt lf,mul_nonneg (Nat.cast_nonneg t) lf]
  have seedTime:(T:ℝ) ≤ Q/2:=by
    have cb:(T:ℝ) ≤ (2:ℝ)^(t+k):=by exact_mod_cast Nat.choose_le_two_pow (t+k) k
    apply cb.trans
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [←pow_succ]
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow];push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (show log (2:ℝ) ≤ 1 by linarith only [log_two_lt_d9]) (show 0 ≤ (t:ℝ)+k+1 by positivity),kt,ts,logM,log_two_gt_d9,mul_nonneg (Nat.cast_nonneg t) lf,Nat.cast_nonneg (α:=ℝ) t]
  let B:=η*p.R^2/(p.n:ℝ)
  have bb:0 < B:=by dsimp [B];positivity
  have et:B*(p.n:ℝ)/p.R^2=η:=by dsimp [B];field_simp
  obtain ⟨D,fail⟩:=degree (min_le_left (r-1) t) ml rr N rp gp (c:=c) rfl slack room cash ep eu risk pay T
    (by linarith only [cash,M2,seedTime]) le_rfl B bb
  exact ⟨D,fun j hj=>by simpa only [et] using fail j hj⟩
end LongTails.Proofs.SeparableLogisticSparseCycle
