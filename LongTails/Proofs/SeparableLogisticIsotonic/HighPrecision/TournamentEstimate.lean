import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentParameters
import Mathlib.Data.Nat.Choose.Basic

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.BinomialEstimate

lemma factorial (d:ℕ) :
    Real.log (d.factorial:ℝ)≤((d:ℝ)+1)*Real.log ((d:ℝ)+1)-d := by
  induction d with
  | zero=>simp
  | succ d ih=>
    let x:ℝ:=(d:ℝ)+1
    have xp:0<x:=by dsimp [x];positivity
    have yp:0<x+1:=by positivity
    have z:=Real.log_le_sub_one_of_pos (div_pos xp yp)
    rw [Real.log_div xp.ne' yp.ne'] at z
    have diff : x/(x+1)*(x+1)=x:=div_mul_cancel₀ _ yp.ne'
    have ht : 1≤(x+1)*(Real.log (x+1)-Real.log x):=by nlinarith only [mul_le_mul_of_nonneg_right z yp.le,diff]
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast
    change Real.log x+Real.log (d.factorial:ℝ)≤(x+1)*Real.log (x+1)-x
    change Real.log (d.factorial:ℝ)≤x*Real.log x-d at ih
    have xd:x=d+1:=rfl
    linarith only [ih,ht,xd]

lemma factorialSharp {d:ℕ} (dp:0<d) :
    Real.log (d.factorial:ℝ)≤((d:ℝ)+1)*Real.log (d:ℝ)-d+2 := by
  have d1:(1:ℝ)≤d:=by exact_mod_cast dp
  have dr:=zero_lt_one.trans_le d1
  have z:=Real.log_le_sub_one_of_pos (show 0<((d:ℝ)+1)/d by positivity)
  rw [Real.log_div (by positivity) dr.ne'] at z
  have eq:(((d:ℝ)+1)/d)*d=d+1:=div_mul_cancel₀ _ dr.ne'
  have ht:(d:ℝ)*(Real.log ((d:ℝ)+1)-Real.log (d:ℝ))≤1:=by nlinarith only [mul_le_mul_of_nonneg_right z dr.le,eq]
  have dif:0≤Real.log ((d:ℝ)+1)-Real.log (d:ℝ):= sub_nonneg.mpr (Real.log_le_log dr (by linarith))
  nlinarith only [factorial d,ht,mul_le_mul_of_nonneg_right d1 dif]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.BinomialEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

lemma weighted {b d K:ℕ} (kp:0<K) (d0:0<d) (dt:d≤b) :
    let t:=b.choose d/K^d
    (d:ℝ)*(Real.log ((b:ℝ)+1-d)-Real.log (d:ℝ)+1)-Real.log (d:ℝ)-2-d*Real.log (K:ℝ)≤Real.log ((t:ℝ)+1) := by
  intro t
  let S:=b.choose d
  have s0:0<S:=Nat.choose_pos dt
  have dr:0<(d:ℝ):=by exact_mod_cast d0
  have br:(d:ℝ)≤b:=by exact_mod_cast dt
  have cast:((b+1-d:ℕ):ℝ)=(b:ℝ)+1-d:=by rw [Nat.cast_sub (by omega : d≤b+1)];push_cast;rfl
  have h:=Nat.pow_sub_le_descFactorial b d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have re: ((b:ℝ)+1-d)^d≤(d.factorial:ℝ)*(S:ℝ):=by rw [←cast];exact_mod_cast h
  have lp:0<(b:ℝ)+1-d:=by linarith
  have lg:=Real.log_le_log (pow_pos lp _) re
  rw [Real.log_pow,Real.log_mul (by positivity) (by exact_mod_cast s0.ne')] at lg
  have j:S<K^d*(t+1):=by
    have h:=Nat.mod_lt S (pow_pos kp d)
    have eq:=Nat.mod_add_div S (K^d)
    dsimp only [t,S] at *;nlinarith only [h,eq]
  have sr:0<(S:ℝ):=by exact_mod_cast s0
  have jj:(S:ℝ)≤(K:ℝ)^d*((t:ℝ)+1):=by exact_mod_cast j.le
  have lj:=Real.log_le_log sr jj
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at lj
  nlinarith only [lg,lj,BinomialEstimate.factorialSharp d0]


lemma thermalCount {L c:ℝ} (h:ThermalInputs L c) :
    Real.log ((horizon L c:ℝ)+4)≤c*Real.log L+2 := by
  let z:=Real.log L
  let b:=clock L c
  let d:=degree L c
  let T:=horizon L c
  obtain ⟨zz,_,v1,_,_,dl,_,_,_,bt,_,_⟩:=thermalGeometry h
  have lp:=h.positive
  have zp:=h.logPos
  have cp:0<c:=by linarith only [h.margin]
  change (b:ℝ)≤L-64*c*z at bt
  have dc:(d:ℝ)≤c:=by linarith only [dl,v1]
  have tl:T≤(b+d)^d:=(Nat.div_le_self ..).trans (Nat.choose_le_pow ..)
  have pool:(b:ℝ)+d≤L:=by nlinarith only [bt,dc,mul_le_mul_of_nonneg_left zz cp.le,cp]
  have pow:(T:ℝ)≤L^d:=(show (T:ℝ)≤((b:ℝ)+d)^d by exact_mod_cast tl).trans (pow_le_pow_left₀ (by positivity) pool _)
  have l1:1≤L:=by apply (Real.log_le_log_iff zero_lt_one lp).mp; rw [Real.log_one];exact zp.le
  have a:=one_le_pow₀ (n:=d) l1
  have e:=Real.log_le_log (show 0<(T:ℝ)+4 by positivity) (show (T:ℝ)+4≤5*L^d by linarith)
  rw [Real.log_mul (by norm_num) (pow_pos lp _).ne',Real.log_pow] at e
  have l5:Real.log 5≤2:=by
    apply (Real.exp_le_exp).mp;rw [Real.exp_log (by norm_num),show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9,sq_nonneg (Real.exp 1-2)]
  nlinarith only [e,l5,mul_le_mul_of_nonneg_right dc zp.le]

lemma count {L c:ℝ} (h:Inputs L c) :
    let z:=Real.log L
    let Q:=Real.log z
    let J:=Q+Real.log Q+1
    let Y:=L/(c*J)
    let T:=horizon L c
    c*(Real.log Y+1)-9*z-20*c/Q≤Real.log ((T:ℝ)+1) ∧ Real.log ((T:ℝ)+4)≤c*z+2 := by
  intro z Q J Y T
  let v:=slack L c
  let d:=degree L c
  let b:=clock L c
  let K:=weight L c
  have lp:=h.positive
  have zp:=h.logPos
  have qp:64≤Q:=h.deep
  have cm:=h.margin
  have cp:0<c:=by linarith
  have qpos:0<Q:=by linarith
  obtain ⟨zz,zq,v1,vc,d2,dl,du,k1,kb,bt,blo,lc⟩:=geometry h
  change 1024≤z at zz
  change 32*Q≤z at zq
  change 1≤v at v1
  change (d:ℝ)+4+v≤c at dl
  change c<(d:ℝ)+5+v at du
  change (K:ℝ)≤Q+Real.log Q+17 at kb
  change (b:ℝ)≤L-64*c*z at bt
  change L*(1-1/c)≤(b:ℝ)+1 at blo
  change Real.log c≤z/2 at lc
  have dn:0<d:=by dsimp only [d];omega
  have dr:0<(d:ℝ):=by exact_mod_cast dn
  have dc:(d:ℝ)≤c:=by linarith only [dl,v1]
  have kn:0<K:=by dsimp only [K];omega
  have kr:0<(K:ℝ):=by exact_mod_cast kn
  have jp:Q≤J:=by dsimp only [J];linarith only [Real.log_nonneg (show 1≤Q by linarith)]
  have jpos:=qpos.trans_le jp
  have yp:0<Y:=div_pos lp (mul_pos cp jpos)
  have ly:Real.log Y=z-Real.log c-Real.log J:=by
    dsimp only [Y];rw [Real.log_div lp.ne' (mul_pos cp jpos).ne',Real.log_mul cp.ne' jpos.ne'];ring
  have lymax:Real.log Y+1≤z+1:=by
    linarith only [ly,Real.log_nonneg (show 1≤c by linarith),Real.log_nonneg (show 1≤J by linarith)]
  have dw:Real.log (K:ℝ)-Real.log J≤16/Q:=by
    have l:=Real.log_le_sub_one_of_pos (div_pos kr jpos)
    rw [Real.log_div kr.ne' jpos.ne'] at l
    have jet:(K:ℝ)≤J+16:=by dsimp only [J];linarith only [kb]
    have kk:(K:ℝ)/J-1≤16/J:=by
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ jpos).mpr
      nlinarith only [jet,div_mul_cancel₀ (16:ℝ) jpos.ne',add_mul (16/J) 1 J,one_mul J]
    exact l.trans (kk.trans (div_le_div_of_nonneg_left (by norm_num) qpos jp))
  have weight:(d:ℝ)*(Real.log (K:ℝ)-Real.log J)≤16*c/Q:=by
    have t:=mul_le_mul_of_nonneg_left dw dr.le
    have dd:=mul_le_mul_of_nonneg_right dc (show 0≤16/Q by positivity)
    linarith only [t,dd,show c*(16/Q)=16*c/Q by ring]
  have ip:0<1/c:=one_div_pos.mpr cp
  have i1:1/c≤1/2:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have rest:0<1-1/c:=by linarith
  have lr:-(2/c)≤Real.log (1-1/c):=by
    have le:=Real.log_le_sub_one_of_pos (inv_pos.mpr rest)
    rw [Real.log_inv] at le
    have rhs:(1-1/c)⁻¹≤1+2/c:=by
      rw [←one_div,div_le_iff₀ rest]
      rw [show 2/c=2*(1/c) by ring]
      nlinarith only [mul_le_mul_of_nonneg_right i1 ip.le]
    linarith only [le,rhs]
  have bot:=Real.log_le_log (mul_pos lp rest) blo
  rw [Real.log_mul lp.ne' rest.ne'] at bot
  change z+Real.log (1-1/c)≤Real.log ((b:ℝ)+1) at bot
  have dd:2≤d:=d2
  have raw:=weighted kn dn (show d≤b+d by omega)
  change _≤Real.log ((T:ℝ)+1) at raw
  push_cast at raw
  have eq:(b:ℝ)+d+1-d=(b:ℝ)+1:=by ring
  rw [eq] at raw
  have pay:-(2:ℝ)≤(d:ℝ)*Real.log (1-1/c):=by
    have aa:=mul_le_mul_of_nonneg_left lr dr.le
    have bb:=mul_le_mul_of_nonneg_right dc ip.le
    have ci: c*(1/c)=1:=by field_simp
    rw [show 2/c=2*(1/c) by ring] at aa
    nlinarith only [aa,bb,ci]
  have rankloss:(c-(d:ℝ))*(Real.log Y+1)≤7*z+2*c/Q:=by
    have L0:=mul_le_mul_of_nonneg_left lymax (sub_nonneg.mpr dc)
    have L1:=mul_le_mul_of_nonneg_right (show c-(d:ℝ)≤5+v by linarith only [du]) (show 0≤z+1 by linarith)
    have coeff:v*(z+1)≤z+1+2*c/Q:=by
      rcases le_total (c/(z*Q)) 1 with small|large
      · change max 1 (c/(z*Q))*(z+1)≤_;rw [max_eq_left small,one_mul];exact le_add_of_nonneg_right (by positivity)
      · change max 1 (c/(z*Q))*(z+1)≤_;rw [max_eq_right large]
        have i:c/(z*Q)*z=c/Q:=by field_simp
        rw [mul_add,i,mul_one,show 2*c/Q=2*(c/Q) by ring]
        have bound:c/(z*Q)≤c/Q:=by rw [←i];exact le_mul_of_one_le_right (by positivity) (by linarith only [zz])
        linarith only [bound,zz]
    linarith only [coeff,L0,L1,zz]
  constructor
  · have lg:=Real.log_le_log dr dc
    have base:(d:ℝ)*(z-Real.log c-Real.log (K:ℝ)+1)-Real.log (d:ℝ)-4≤Real.log ((T:ℝ)+1):=by
      nlinarith only [raw,mul_le_mul_of_nonneg_left bot dr.le,pay,mul_le_mul_of_nonneg_left lg dr.le]
    have adj:(d:ℝ)*(Real.log Y+1)-16*c/Q-Real.log (d:ℝ)-4≤Real.log ((T:ℝ)+1):=by
      rw [ly]
      nlinarith only [base,weight]
    rw [show 16*c/Q=16*(c/Q) by ring] at adj
    rw [show 2*c/Q=2*(c/Q) by ring] at rankloss
    rw [show 20*c/Q=20*(c/Q) by ring]
    nlinarith only [adj,rankloss,lc,zz,lg,div_nonneg cp.le qpos.le]
  · exact thermalCount h.toThermal

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate


lemma factorialRoom {d:ℕ} (dn:0<d) :
    let A:=Real.sqrt (d:ℝ)*((d:ℝ)/Real.exp 1)^d
    A≤(d.factorial:ℝ) ∧ (d.factorial:ℝ)≤3*A := by
  intro A
  have dr:0<(d:ℝ):=by exact_mod_cast dn
  have sq:=Stirling.le_factorial_stirling d
  have pi2:1≤2*Real.pi:=by linarith only [Real.pi_gt_three]
  have lower:Real.sqrt (d:ℝ)≤Real.sqrt (2*Real.pi*d):=Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_right pi2 dr.le])
  have comp:Stirling.stirlingSeq d≤Stirling.stirlingSeq 1:=by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero dn.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq,div_le_iff₀ (by positivity)] at comp
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at comp
  have eq:Real.exp 1/Real.sqrt 2*(Real.sqrt 2*Real.sqrt (d:ℝ)*((d:ℝ)/Real.exp 1)^d)=Real.exp 1*A:=by
    dsimp only [A];field_simp
  rw [eq] at comp
  exact ⟨(mul_le_mul_of_nonneg_right lower (by positivity)).trans sq, comp.trans
    (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤3) (by dsimp only [A];positivity))⟩

noncomputable def closed (L c:ℝ):ℕ:=
  let d:=degree L c
  let K:=weight L c
  ⌊(Real.exp 1*L/((d:ℝ)*K))^d/(8*Real.sqrt (d:ℝ))⌋₊

lemma comparisonClock {L c:ℝ} (h:Inputs L c) :
    closed L c≤horizon L c ∧ horizon L c+1≤8*(closed L c+1) := by
  let d:=degree L c
  let b:=clock L c
  let K:=weight L c
  let z:=Real.log L
  let A:=Real.sqrt (d:ℝ)*((d:ℝ)/Real.exp 1)^d
  let F:=(Real.exp 1*L/((d:ℝ)*K))^d/(8*Real.sqrt (d:ℝ))
  let C:=(b+d).choose d
  let t:=64*c*z/L
  have lp:=h.positive
  have zp:=h.logPos
  have cp:0<c:=by linarith only [h.margin]
  obtain ⟨zz,_,v1,_,d2,dl,_,k1,_,bt,_,_⟩:=geometry h
  change (b:ℝ)≤L-64*c*z at bt
  change 1024≤z at zz
  have dn:0<d:=by dsimp only [d];omega
  have dr:0<(d:ℝ):=by exact_mod_cast dn
  have d1:(1:ℝ)≤d:=by exact_mod_cast dn
  have dc:(d:ℝ)≤c:=by dsimp only [d];linarith only [dl,v1]
  have kr:0<(K:ℝ):=by exact_mod_cast (show 0<K by dsimp only [K];omega)
  have ap:0<A:=by dsimp only [A];positivity
  have fpos:0<F:=by dsimp only [F];positivity
  have kp:0<(K:ℝ)^d:=pow_pos kr _
  obtain ⟨flo,fhi⟩:=factorialRoom dn
  change A≤(d.factorial:ℝ) at flo
  change (d.factorial:ℝ)≤3*A at fhi
  have room:2^16*c^2*z≤L:=h.room
  have tp:0<t:=by dsimp only [t];positivity
  have dt:(d:ℝ)*t≤1/2:=by
    dsimp only [t];rw [←mul_div_assoc,div_le_iff₀ lp]
    nlinarith only [room,mul_le_mul_of_nonneg_right dc (show 0≤c*z by positivity),mul_nonneg (sq_nonneg c) zp.le]
  have t1:t≤1/2:=by nlinarith only [dt,mul_le_mul_of_nonneg_right d1 tp.le]
  have rest:0≤1-t:=by linarith
  have cut:1/2≤(1-t)^d:=by
    have a:=one_add_mul_le_pow (show -(2:ℝ)≤ -t by linarith only [t1]) d
    rw [←sub_eq_add_neg] at a;nlinarith only [a,dt]
  have be:L*(1-t)≤(b:ℝ)+1:=by
    have v:=Nat.lt_floor_add_one (L-64*c*z)
    change L-64*c*z<(b:ℝ)+1 at v
    have k:t*L=64*c*z:=div_mul_cancel₀ _ lp.ne'
    nlinarith only [k,v]
  have powb:L^d/2≤((b:ℝ)+1)^d:=by
    have bb:=pow_le_pow_left₀ (mul_nonneg lp.le rest) be d
    rw [mul_pow] at bb
    nlinarith only [bb,mul_le_mul_of_nonneg_left cut (pow_nonneg lp.le d)]
  have lo:=Nat.pow_sub_le_descFactorial (b+d) d
  have hi:=Nat.descFactorial_le_pow (b+d) d
  rw [Nat.descFactorial_eq_factorial_mul_choose,show b+d+1-d=b+1 by omega] at lo
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hi
  have prodlo:((b:ℝ)+1)^d≤(d.factorial:ℝ)*(C:ℝ):=by exact_mod_cast lo
  have prodhi:(d.factorial:ℝ)*(C:ℝ)≤((b:ℝ)+d)^d:=by exact_mod_cast hi
  have total:(b:ℝ)+d≤L:=by nlinarith only [bt,dc,mul_le_mul_of_nonneg_left zz cp.le,cp]
  have upper: A*(C:ℝ)≤L^d:=(mul_le_mul_of_nonneg_right flo (Nat.cast_nonneg C)).trans (prodhi.trans (pow_le_pow_left₀ (by positivity) total _))
  have lower:L^d≤6*(A*(C:ℝ)):=by nlinarith only [powb,prodlo,mul_le_mul_of_nonneg_right fhi (Nat.cast_nonneg (α:=ℝ) C)]
  have id:8*F*(A*(K:ℝ)^d)=L^d:=by
    dsimp only [F,A]
    simp only [div_pow,mul_pow]
    field_simp
  have tv:0≤(C:ℝ)/(K:ℝ)^d:=div_nonneg (Nat.cast_nonneg _) kp.le
  have v0:((C:ℝ)/(K:ℝ)^d)*(K:ℝ)^d=C:=div_mul_cancel₀ _ kp.ne'
  have between:F≤(C:ℝ)/(K:ℝ)^d ∧ (C:ℝ)/(K:ℝ)^d≤8*F:=by
    constructor <;> apply (le_of_mul_le_mul_right (a:=A*(K:ℝ)^d) _ (mul_pos ap kp))
    · nlinarith only [id,lower,congrArg (fun x:ℝ=>A*x) v0,mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) C)]
    · nlinarith only [id,upper,congrArg (fun x:ℝ=>A*x) v0]
  have exactFloor:⌊(C:ℝ)/(K:ℝ)^d⌋₊=horizon L c:=by rw [←Nat.cast_pow,Nat.floor_div_eq_div];rfl
  have left:closed L c≤horizon L c:=exactFloor ▸ Nat.floor_le_floor between.1
  have a:(horizon L c:ℝ)≤(C:ℝ)/(K:ℝ)^d:=exactFloor ▸ Nat.floor_le tv
  have b': F<(closed L c:ℝ)+1:=Nat.lt_floor_add_one _
  have end':(horizon L c:ℝ)<8*((closed L c:ℝ)+1):=by linarith only [a,between.2,b']
  have e:horizon L c<8*(closed L c+1):=by exact_mod_cast end'
  exact ⟨left,e⟩
noncomputable def adjusted (L c:ℝ):ℕ:=
  let d:=degree L c
  let K:=weight L c
  ⌊(Real.exp 1*(L-64*c*Real.log L)/((d:ℝ)*K))^d/(3*Real.sqrt (d:ℝ))⌋₊

lemma adjustedClock {L c:ℝ} (h:ThermalInputs L c) : adjusted L c≤horizon L c := by
  let d:=degree L c
  let K:=weight L c
  let b:=clock L c
  let C:=(b+d).choose d
  let U:=L-64*c*Real.log L
  have cp:0<c:=by linarith only [h.margin]
  have up:0≤U:=by dsimp only [U];nlinarith only [h.room,mul_nonneg cp.le h.logPos.le]
  obtain ⟨_,_,_,_,dd,_,_,kk,_,_,bot,_⟩:=thermalGeometry h
  change U<(b:ℝ)+1 at bot
  have dn:0<d:=by dsimp only [d];omega
  have dr:0<(d:ℝ):=by exact_mod_cast dn
  have kr:0<(K:ℝ):=by exact_mod_cast (show 0<K by dsimp only [K];omega)
  let A:=Real.sqrt (d:ℝ)*((d:ℝ)/Real.exp 1)^d
  let F:=(Real.exp 1*U/((d:ℝ)*K))^d/(3*Real.sqrt (d:ℝ))
  have ap:0<A:=by dsimp only [A];positivity
  have kp:=pow_pos kr d
  have lo:=Nat.pow_sub_le_descFactorial (b+d) d
  rw [Nat.descFactorial_eq_factorial_mul_choose,show b+d+1-d=b+1 by omega] at lo
  have prod:((b:ℝ)+1)^d≤(d.factorial:ℝ)*(C:ℝ):=by exact_mod_cast lo
  have raw:U^d≤3*A*(C:ℝ):=(pow_le_pow_left₀ up bot.le _).trans (prod.trans (mul_le_mul_of_nonneg_right (factorialRoom dn).2 (Nat.cast_nonneg _)))
  have id:3*F*(A*(K:ℝ)^d)=U^d:=by dsimp only [F,A];simp only [div_pow,mul_pow];field_simp
  have rat: F≤(C:ℝ)/(K:ℝ)^d:=by
    apply (le_div_iff₀ kp).mpr
    apply le_of_mul_le_mul_left (a:=3*A) (by nlinarith only [id,raw]) (by positivity)
  change ⌊F⌋₊≤horizon L c
  convert Nat.floor_le_floor rat using 1
  rw [←Nat.cast_pow,Nat.floor_div_eq_div]
  rfl

lemma preserves {L c:ℝ} (h:Inputs L c) : closed L c≤adjusted L c := by
  let z:=Real.log L
  let d:=degree L c
  let K:=weight L c
  let t:=64*c*z/L
  have lp:=h.positive
  have zp:=h.logPos
  have cp:0<c:=by linarith only [h.margin]
  obtain ⟨_,_,v1,_,dd,dl,_,kk,_,_,_,_⟩:=geometry h
  have dn:0<d:=by dsimp only [d];omega
  have dr:0<(d:ℝ):=by exact_mod_cast dn
  have dc:(d:ℝ)≤c:=by dsimp only [d];linarith only [dl,v1]
  have kr:0<(K:ℝ):=by exact_mod_cast (show 0<K by dsimp only [K];omega)
  have tp:0<t:=by dsimp only [t];positivity
  have dt:(d:ℝ)*t≤1/2:=by
    dsimp only [t];rw [←mul_div_assoc,div_le_iff₀ lp]
    nlinarith only [h.room,mul_le_mul_of_nonneg_right dc (show 0≤c*z by positivity),mul_nonneg (sq_nonneg c) zp.le]
  have dr1:(1:ℝ)≤d:=by exact_mod_cast dn
  have t1:t≤1/2:=by nlinarith only [dt,mul_le_mul_of_nonneg_right dr1 tp.le]
  have cut:1/2≤(1-t)^d:=by
    have a:=one_add_mul_le_pow (show -(2:ℝ)≤-t by linarith only [t1]) d
    rw [←sub_eq_add_neg] at a;nlinarith only [a,dt]
  have b:L-64*c*z=L*(1-t):=by dsimp only [t];field_simp
  let base:=Real.exp 1*L/((d:ℝ)*K)
  have fs:0<base:=by dsimp only [base];positivity
  apply Nat.floor_le_floor
  change base^d/(8*Real.sqrt (d:ℝ))≤(Real.exp 1*(L-64*c*z)/((d:ℝ)*K))^d/(3*Real.sqrt (d:ℝ))
  rw [b,show Real.exp 1*(L*(1-t))/((d:ℝ)*K)=base*(1-t) by dsimp only [base];ring,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have gain:=mul_le_mul_of_nonneg_left cut (pow_nonneg fs.le d)
  nlinarith only [mul_le_mul_of_nonneg_right gain (Real.sqrt_nonneg d),mul_nonneg (pow_nonneg fs.le d) (Real.sqrt_nonneg d)]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
