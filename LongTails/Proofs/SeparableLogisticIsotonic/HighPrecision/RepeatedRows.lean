import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Parameters
import LongTails.Proofs.SeparableLogisticRepeatedBudget

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

lemma quadratic {B r N c u : ℝ} (rpos:0<r) (up:0<u) (bp:0<B)
    (dis:0≤B^2-4*r^2*c) (feasible:c*r*u^2-B*N*u+r*N^2≤0) :
    2*r*N/(B+Real.sqrt (B^2-4*r^2*c))≤u := by
  let d:=Real.sqrt (B^2-4*r^2*c)
  have ds:0≤d:=Real.sqrt_nonneg _
  have eq:d^2=B^2-4*r^2*c:=Real.sq_sqrt dis
  apply (div_le_iff₀ (show 0<B+d by linarith)).mpr
  have comp : (2*r*N-u*B)^2≤(u*d)^2 := by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos rpos.le feasible, congrArg (fun x:ℝ=>u^2*x) eq]
  nlinarith only [le_of_sq_le_sq comp (mul_nonneg up.le ds)]

lemma nativeFit {c r N : ℝ} (cm:128≤c) (rp:2≤r) (rmax:r+2≤c) (big:9*c≤N) :
    let B:=N*(c-1)-2*r
    let s:=2*r*N/(B+Real.sqrt (B^2-4*r^2*c))
    let a:=(1-s)/(r-1)
    2*r*Real.sqrt c≤B ∧ 0<s ∧ s<1 ∧ 0<a ∧ a≤1 ∧ 1/a≤4*c^2 := by
  intro B s a
  have np:0<N:=by linarith
  have cp:0<c:=by linarith
  have rr:0<r:=by linarith
  have sq:=Real.sq_sqrt cp.le
  have sr:=Real.sqrt_nonneg c
  have root : Real.sqrt c≤c := by nlinarith only [sq,sr,cm,sq_nonneg (Real.sqrt c-1)]
  have Bbound : 2*r*c≤B := by
    dsimp [B];nlinarith only [mul_nonneg (show 0≤N-9*c by linarith) (show 0≤c-1 by linarith),
      mul_le_mul_of_nonneg_right rmax cp.le,cm,rmax,sq_nonneg (c-1)]
  have bp : 0<B := (by positivity : 0<2*r*c).trans_le Bbound
  have disc : 2*r*Real.sqrt c≤B := (mul_le_mul_of_nonneg_left root (by positivity)).trans Bbound
  have rad : 0≤B^2-4*r^2*c := by
    have h:=mul_self_le_mul_self (mul_nonneg (by positivity : 0≤2*r) sr) disc
    nlinarith only [h,congrArg (fun x:ℝ=>r^2*x) sq]
  let u:=1-1/(4*c)
  have inv : (1/(4*c))*(4*c)=1 := div_mul_cancel₀ _ (by positivity)
  have ip : 0<1/(4*c) := by positivity
  have i1 : 1/(4*c)≤1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have u1 : u≤1 := by dsimp [u];linarith
  have up : 0<u := by dsimp [u];linarith
  have rel : c*u=c-1/4 := by dsimp [u];linear_combination -inv/4
  have feas : c*r*u^2-B*N*u+r*N^2≤0 := by
    have b1 : r*c≤N^2/16 := by
      nlinarith only [mul_self_le_mul_self (show 0≤9*c by positivity) big,
        mul_le_mul_of_nonneg_right rmax cp.le,sq_nonneg c,cp]
    have b2 : 2*r≤N/4 := by linarith
    have dec : (c-1)*u≥r+3/4 := by nlinarith only [rel,u1,rmax]
    have u2 : u^2≤1 := (sq_le_one_iff₀ up.le).2 u1
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_right dec (sq_nonneg N),b1,
      mul_le_mul_of_nonneg_left u2 (mul_nonneg cp.le rr.le),
      mul_le_mul_of_nonneg_left u1 (show 0≤2*r*N by positivity),
      mul_le_mul_of_nonneg_right b2 np.le, sq_nonneg N]
  have su : s≤u := quadratic rr up bp rad feas
  have sx : s<1 := by dsimp only [u] at su;linarith
  have sp : 0<s:= by dsimp only [s];positivity
  have denom : 0<r-1 := by linarith
  have ap : 0<a:=div_pos (by linarith) denom
  refine ⟨disc,sp,sx,ap,(div_le_one denom).mpr (by linarith),?_⟩
  rw [div_le_iff₀ ap]
  have af : a*(r-1)=1-s := div_mul_cancel₀ _ denom.ne'
  have reserve : 1≤(4*c)*(1-s) := by
    dsimp only [u] at su
    nlinarith only [inv,mul_le_mul_of_nonneg_right su cp.le]
  nlinarith only [reserve,congrArg (fun x:ℝ=>4*c*x) af,
    mul_le_mul_of_nonneg_right (show r-1≤c by linarith) (mul_nonneg cp.le ap.le)]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

lemma nativeRadix {L c a X:ℝ} {s q:ℕ} (cm:128≤c) (Lp:0<L)
    (size:2^18*c^2≤Real.sqrt L) (sp:(1:ℝ)≤s) (sc:(s:ℝ)+1≤c)
    (qp:(1:ℝ)≤q) (qc:(q:ℝ)≤c) (logc:Real.log (96*c)≤3*q)
    (ap:0<a) (a1:a<1) (ac:1/a≤4*c^2)
    (rank:(s:ℝ)+1≤X) (xmax:X≤4*c^2) :
    let r:=(s:ℝ)+1
    let M:=L/(2^16*r*q)
    let V:=Real.exp (L/100)/(1024*X)
    M ≤ ((max 1 ⌊min (V^(1/(s:ℝ))/2) (Real.log V/(2*s*Real.log (1/a)))⌋₊-1:ℕ):ℝ) := by
  intro r M V
  have cp:0<c:=by linarith
  have sr:0<(s:ℝ):=by linarith
  have qr:0<(q:ℝ):=by linarith
  have rr:0<r:=by dsimp only [r];linarith
  have xp:0<X:=by linarith
  have vp:0<V:=div_pos (Real.exp_pos _) (by positivity)
  have root:=Real.sqrt_pos.mpr Lp
  have sq:=Real.sq_sqrt Lp.le
  have root1:1≤Real.sqrt L:=by nlinarith only [size,cm,sq_nonneg (c-1)]
  have top:Real.sqrt L≤L:=by nlinarith only [sq,mul_le_mul_of_nonneg_right root1 root.le]
  have L1:=root1.trans top
  have big:=size.trans top
  have lv:Real.log V=L/100-Real.log (1024*X):=by dsimp only [V];rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  have cost:Real.log (1024*X)≤3*c:=by
    have h:1024*X≤4096*c^2:=by linarith only [xmax]
    have le:=Real.log_le_log (show 0<1024*X by positivity) h
    rw [Real.log_mul (by norm_num) (sq_pos_of_pos cp).ne', show (4096:ℝ)=2^12 by norm_num,Real.log_pow,Real.log_pow] at le
    push_cast at le;linarith only [le,cm,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos cp]
  have lV:L/128≤Real.log V:=by nlinarith only [lv,cost,big,sq_nonneg (c-1),cm]
  have aq:0<Real.log (1/a):=Real.log_pos ((one_lt_div ap).mpr a1)
  have al:Real.log (1/a)≤6*q:=by
    have z:=Real.log_le_log (one_div_pos.mpr ap) ac
    have sqr:4*c^2≤(96*c)^2:=by nlinarith only [sq_nonneg c]
    have b:=Real.log_le_log (by positivity : 0<4*c^2) sqr
    rw [Real.log_pow] at b;push_cast at b;linarith only [b,z,logc]
  have mi:M*(2^16*r*q)=L:=div_mul_cancel₀ _ (by positivity)
  have mp:0≤M:=div_nonneg Lp.le (by positivity)
  have r1:1≤r:=by dsimp [r];linarith
  have m4:4≤M:=by
    by_contra! bad
    have hh:=mul_lt_mul_of_pos_right bad (show 0<2^16*r*(q:ℝ) by positivity)
    nlinarith only [hh,mi,big,mul_le_mul sc qc qr.le cp.le]
  have ml:M≤L:=by
    have b:=one_le_mul_of_one_le_of_one_le r1 qp
    nlinarith only [mul_le_mul_of_nonneg_left b mp,mi,mp]
  have first:M+2≤Real.log V/(2*s*Real.log (1/a)):=by
    rw [le_div_iff₀ (by positivity)]
    have rEq:r=(s:ℝ)+1:=rfl
    nlinarith only [mul_le_mul_of_nonneg_left al (show 0≤(M+2)*(2*(s:ℝ)) by positivity),
      mi,lV, mul_le_mul_of_nonneg_right (show (s:ℝ)≤r by linarith only [rEq]) (mul_nonneg mp qr.le),
      mul_le_mul_of_nonneg_left (show (s:ℝ)≤r by linarith only [rEq]) qr.le,
      mul_nonneg (show 0≤M-4 by linarith) (mul_nonneg rr.le qr.le)]
  have logL:Real.log (8*L)≤3*Real.sqrt L:=by
    have e:=Real.log_le_sub_one_of_pos root
    rw [Real.log_sqrt Lp.le] at e
    rw [Real.log_mul (by norm_num) Lp.ne',show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    push_cast;linarith only [e,root1,Real.log_two_lt_d9]
  have slog:(s:ℝ)*Real.log (8*L)≤Real.log V:=by
    have h:384*(s:ℝ)≤Real.sqrt L:=by nlinarith only [size,sc,sq_nonneg (c-1),cm]
    nlinarith only [sq,mul_le_mul_of_nonneg_left logL sr.le,mul_le_mul_of_nonneg_right h root.le,lV]
  have second:M+2≤V^(1/(s:ℝ))/2:=by
    rw [Real.rpow_def_of_pos vp]
    have h:Real.log (8*L)≤Real.log V*(1/(s:ℝ)):=by rw [←div_eq_mul_one_div,le_div_iff₀ sr];linarith only [slog,mul_comm (s:ℝ) (Real.log (8*L))]
    have z:=Real.exp_le_exp.mpr h
    rw [Real.exp_log (by positivity)] at z
    linarith only [ml,L1,z]
  let v:=min (V^(1/(s:ℝ))/2) (Real.log V/(2*s*Real.log (1/a)))
  have val:M+2≤v:=le_min second first
  have f:1≤⌊v⌋₊:=Nat.le_floor (by exact_mod_cast (show (1:ℝ)≤v by linarith))
  change M≤((max 1 ⌊v⌋₊-1:ℕ):ℝ)
  rw [max_eq_right f,Nat.cast_sub f,Nat.cast_one]
  linarith only [Nat.lt_floor_add_one v,val]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs

lemma repeatedLower {p:Params} (margin:128≤(p.R/p.γ)^2) (samples:10*(p.R/p.γ)^2≤(p.n:ℝ))
    (ep:0<p.ε) (lp:0<span p.n p.ε) (room:2^18*((p.R/p.γ)^2)^2≤Real.sqrt (span p.n p.ε)) (rp:0<p.R) (yp:0<p.γ) :
    let c:=(p.R/p.γ)^2
    let r:=level c+1
    (unitPrice p.n c p.ε)^(level c) ≤ (SeparableLogisticRepeatedBudget.term p r ((p.n:ℕ)-r):ℝ) := by
  intro c r
  let n:ℝ:=p.n
  let s:=level c
  let q:=bits c
  let k:=(p.n:ℕ)-r
  let N:ℝ:=k
  let L:=span n p.ε
  have np:0<n:=by dsimp only [n];exact_mod_cast p.n.pos
  have cp:0<c:=by dsimp only [c];linarith only [margin]
  obtain ⟨s125,sc,cs,q6,qc,lq⟩:=rankFacts margin
  have se:(s:ℝ)+3≤c:=sc
  have sn:125≤s:=s125
  have q1:(1:ℝ)≤q:=by exact_mod_cast (show 1≤q by dsimp only [q,c] at *;omega)
  have s1:(1:ℝ)≤s:=by exact_mod_cast (show 1≤s by omega)
  have re:(r:ℝ)=(s:ℝ)+1:=by dsimp only [r,s];push_cast;rfl
  have r2:2≤(r:ℝ):=by linarith
  have rc:(r:ℝ)+2≤c:=by linarith
  have cn:10*c≤n:=samples
  have rn:(r:ℝ)≤n:=by linarith
  have nk:r≤(p.n:ℕ):=by dsimp only [n] at rn;exact_mod_cast rn
  have eq:N=n-r:=by dsimp only [N,k,n];rw [Nat.cast_sub nk]
  have big:9*c≤N:=by rw [eq];linarith
  let B:=N*(c-1)-2*r
  let d:=2*r*N/(B+Real.sqrt (B^2-4*r^2*c))
  let a:=(1-d)/((r:ℝ)-1)
  obtain ⟨gate,dp,d1,ap,_,ac⟩:=nativeFit margin r2 rc big
  change 2*(r:ℝ)*Real.sqrt c≤B at gate
  change 0<d at dp
  change d<1 at d1
  change 0<a at ap
  change 1/a≤4*c^2 at ac
  have cg:Real.sqrt c=p.R/p.γ:=Real.sqrt_sq (div_pos rp yp).le
  rw [cg] at gate
  have a1:a<1:=by dsimp only [a];rw [div_lt_one (by linarith : 0<(r:ℝ)-1)];linarith
  let X:=max (r:ℝ) (max (c/r) (1/a))
  have x4:X≤4*c^2:=by
    have cm:=margin
    have c4:c≤4*c^2:=by nlinarith only [sq_nonneg (c-1),cm]
    apply max_le (by linarith only [rc,c4]) (max_le _ ac)
    rw [div_le_iff₀ (by linarith : 0<(r:ℝ))]
    nlinarith only [c4,mul_le_mul_of_nonneg_right r2 (sq_nonneg c),sq_nonneg c]
  have rad:=nativeRadix (c:=c) (L:=L) (a:=a) (X:=X) margin lp room
    s1 (by linarith only [se]) q1 qc lq ap a1 ac (re ▸ le_max_left ..) x4
  have ri:r-1=s:=by dsimp [r,s]
  have qeq:(1/(2*n*p.ε))^(1/100:ℝ)=Real.exp (L/100):=by
    rw [Real.rpow_def_of_pos (one_div_pos.mpr (by positivity))]
    dsimp only [L,span];congr 1;ring
  unfold SeparableLogisticRepeatedBudget.term
  dsimp only
  change _≤((if 2*(r:ℝ)*(p.R/p.γ)≤B ∧ d<1 then _ else 0:ℕ):ℝ)
  rw [ite_eq_left ⟨gate,d1⟩,Nat.cast_pow,ri]
  apply pow_le_pow_left₀ (show 0≤unitPrice n c p.ε from div_nonneg lp.le (by positivity))
  change _≤((max 1 ⌊min (((1/(2*n*p.ε))^(1/100:ℝ)/(1024*X))^(1/(s:ℝ))/2)
    (Real.log ((1/(2*n*p.ε))^(1/100:ℝ)/(1024*X))/(2*s*Real.log (1/a)))⌋₊-1:ℕ):ℝ)
  rw [qeq]
  exact rad

lemma nativeLower {p:Params} (h:Inputs p.n ((p.R/p.γ)^2) p.ε) (rp:0<p.R) (yp:0<p.γ) :
    let c:=(p.R/p.γ)^2
    let r:=level c+1
    (unitPrice p.n c p.ε)^(level c) ≤ (SeparableLogisticRepeatedBudget.term p r ((p.n:ℕ)-r):ℝ) :=
  repeatedLower h.margin h.samples h.pos (accuracy h).2.2.2.1 (bigCosts h.margin (accuracy h).2.2.2.1 h.growing).1 rp yp

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
