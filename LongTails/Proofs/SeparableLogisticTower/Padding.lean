import LongTails.Proofs.SeparableLogisticTower.StepSizes
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open SeparableLogisticNestedPair
noncomputable section
set_option exponentiation.threshold 2048
def divisor (s:ℕ):ℝ:=(10:ℝ)^(100*s*(s+5)+25)
def points (s:ℕ):ℕ+:=⟨5+2*s,by omega⟩
lemma count_cost {s:ℕ} (sp:0<s):
    let m:ℝ:=(points s:ℕ)
    let h:ℝ:=((4+2*s:ℕ):ℝ)
    10^13*m*h≤divisor s:=by
  intro m h
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero sp.ne'
  have mem:=memory j
  have scale:10^6*power (j+1)≤divisor (j+1):=by
    rw [grid_power,divisor,←pow_add];apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10)
    nlinarith only [Nat.zero_le j,Nat.zero_le (j*j)]
  change 10^13*((5+2*(j+1):ℕ):ℝ)*((4+2*(j+1):ℕ):ℝ)≤_
  push_cast
  nlinarith only [mem,scale,Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]

lemma pad_bill {s T:ℕ} {v C g B ε:ℝ} (more:0<s) (v1:1≤v) (ep:0<ε) (C1:1≤C) (fee:C*g^2=1)
    (risk:65536*(points s:ℝ)*ε*v^(2+2*s)≤1)
    (time:(T:ℝ)≤v^(s+3)/divisor s)
    (heat:B≤400000*ThermalResolution.heat (v^(4+2*s)))
    (trade:ε*v^(3*s+7)*(1+Real.log v)≤C+1):
    ((points s:ℝ)*(2*ε))*T*(1+2*B*g^2)≤1/1000:=by
  let m:ℝ:=points s
  let h:ℝ:=((4+2*s:ℕ):ℝ)
  let K:=divisor s
  have m1:1≤m:=by dsimp only [m]; exact_mod_cast (points s).pos
  have h1:1≤h:=by dsimp only [h]; exact_mod_cast (show 1≤4+2*s by omega)
  have Kp:0<K:=by dsimp [K,divisor];positivity
  have pos:0<v:=zero_lt_one.trans_le v1
  have lg:=Real.log_nonneg v1
  have sp:(T:ℝ)*K≤v^(s+3):=(le_div_iff₀ Kp).mp time
  have small:ε*((T:ℝ)*K)≤1:=by
    have powers:=pow_le_pow_right₀ v1 (show s+3≤2+2*s by omega)
    have upper:=mul_le_mul_of_nonneg_left (sp.trans powers) ep.le
    have base:=mul_le_mul_of_nonneg_right m1 (mul_nonneg ep.le (pow_nonneg pos.le (2+2*s)))
    change 65536*m*ε*v^(2+2*s)≤1 at risk
    nlinarith only [upper,base,risk]
  have thermal:B≤6400000*h*v^(4+2*s)*(1+Real.log v):=by
    simp only [ThermalResolution.heat,Real.log_pow] at heat
    change B≤400000*(v^(4+2*s)*(16+8*(h*Real.log v))) at heat
    have p0:=pow_nonneg pos.le (4+2*s)
    nlinarith only [heat,mul_le_mul_of_nonneg_right h1 p0,mul_nonneg (mul_nonneg (zero_le_one.trans h1) p0) lg]
  have cap:(T:ℝ)*K*B≤6400000*h*(v^(3*s+7)*(1+Real.log v)):=by
    have u:=mul_le_mul_of_nonneg_left thermal (mul_nonneg (Nat.cast_nonneg T) Kp.le)
    have ub:=mul_le_mul_of_nonneg_right sp (show 0≤6400000*h*v^(4+2*s)*(1+Real.log v) by positivity)
    have eq:v^(s+3)*(6400000*h*v^(4+2*s)*(1+Real.log v))=6400000*h*(v^(3*s+7)*(1+Real.log v)):=by
      rw [show 3*s+7=(s+3)+(4+2*s) by omega,pow_add];ring
    exact u.trans (ub.trans_eq eq)
  have paid:ε*((T:ℝ)*K*B)*g^2≤12800000*h:=by
    have f:=mul_le_mul_of_nonneg_left cap ep.le
    have c:=mul_le_mul_of_nonneg_left trade (show 0≤6400000*h by linarith only [h1])
    have t:ε*((T:ℝ)*K*B)≤12800000*h*C:=by
      have u:=mul_le_mul_of_nonneg_left (show C+1≤2*C by linarith only [C1]) (show 0≤6400000*h by linarith only [h1])
      linarith only [f,c,u,show ε*(6400000*h*(v^(3*s+7)*(1+Real.log v)))=6400000*h*(ε*v^(3*s+7)*(1+Real.log v)) by ring,show 6400000*h*(2*C)=12800000*h*C by ring]
    have u:=mul_le_mul_of_nonneg_right t (sq_nonneg g)
    rw [mul_assoc (12800000*h),fee,mul_one] at u
    exact u
  have k:10^13*m*h≤K:=count_cost more
  have due:ε*((T:ℝ)*K)*(1+2*B*g^2)≤25600001*h:=by nlinarith only [small,paid,h1]
  have u:=mul_le_mul_of_nonneg_left due (show 0≤2*m by linarith only [m1])
  apply (le_of_mul_le_mul_right ?_ Kp)
  change m*(2*ε)*T*(1+2*B*g^2)*K≤1/1000*K
  nlinarith only [u,k,mul_nonneg (zero_le_one.trans m1) (zero_le_one.trans h1)]
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair
noncomputable section
set_option exponentiation.threshold 2048
lemma padded {s:ℕ} {p:Params} (sp:0<s) (hn:(points s:ℕ)<p.n) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    {c v:ℝ} (geom:(p.R/p.γ)^2=c) (large:(10:ℝ)^(400*s)≤v) (room:v≤c-1)
    (risk:65536*(points s:ℝ)*p.ε*v^(2+2*s)≤1) (trade:p.ε*v^(3*s+7)*(1+Real.log v)≤c)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) (time:(T:ℝ)≤v^(s+3)/divisor s):
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  let m:=points s
  have n2:2≤(m:ℕ):=by change 2≤5+2*s;omega
  have mp:0<(m:ℝ):=by exact_mod_cast m.pos
  have Y:=Scale.fromCost sp large
  have v1:1≤v:=by linarith only [Y.large,Y.order]
  have vp:=zero_lt_one.trans_le v1
  let A:=ThermalResolution.heat (100000*v^(4+2*s))
  let h:=η*p.R^2/(m:ℝ)
  by_cases hot:2*A≤h
  · apply SeparableLogisticVariablePadding.realize m n2 hn rp gp ep v v1 (by rw [geom];linarith only [room]) η pos T
    dsimp only
    intro _ α lo _
    let q:Params:=⟨m,2*p.ε,p.R/Real.sqrt v,p.R⟩
    let g:=(Real.sqrt v)⁻¹
    let B:=α*p.R^2/(m:ℝ)
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr vp)
    have gc:v*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt vp.le,mul_inv_cancel₀ vp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt v)⁻¹=p.R/Real.sqrt v;rw [div_eq_mul_inv]
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/(m:ℝ))*(m:ℝ)/p.R^2=α;field_simp
    have heat:A≤B:=by
      apply (le_div_iff₀ mp).mpr
      have h₁:2*A*(m:ℝ)≤η*p.R^2:=(le_div_iff₀ mp).mp hot
      nlinarith only [h₁,mul_le_mul_of_nonneg_right lo (sq_nonneg p.R)]
    have gap:(q.n:ℝ)*q.ε<1/(16384*v^(2+2*s)):=by
      apply (lt_div_iff₀ (mul_pos (by norm_num) (pow_pos vp _))).mpr
      change (m:ℝ)*(2*p.ε)*(16384*v^(2+2*s))<1
      change 65536*(m:ℝ)*p.ε*v^(2+2*s)≤1 at risk
      nlinarith only [risk]
    have strict:(T:ℝ)<v^(s+3)/(10:ℝ)^(100*s*(s+5)+24):=by
      apply time.trans_lt
      apply div_lt_div_of_pos_left (pow_pos vp _) (by positivity)
      exact pow_lt_pow_right₀ (by norm_num) (show 100*s*(s+5)+24<100*s*(s+5)+25 by omega)
    obtain ⟨I,H⟩:=high (p:=q) (B:=B) sp rfl large gp' rp hg gc gap heat T strict
    rw [step] at H
    exact ⟨I,H T le_rfl⟩
  · let C:=c-1
    have C1:1≤C:=v1.trans room
    have Cp:0<C:=zero_lt_one.trans_le C1
    apply SeparableLogisticVariablePadding.realize m n2 hn rp gp ep C C1 (by rw [geom];dsimp only [C];linarith) η pos T
    dsimp only
    intro _ α lo hi
    let q:Params:=⟨m,2*p.ε,p.R/Real.sqrt C,p.R⟩
    let g:=(Real.sqrt C)⁻¹
    let B:=α*p.R^2/(m:ℝ)
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr Cp)
    have gc:C*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt Cp.le,mul_inv_cancel₀ Cp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt C)⁻¹=p.R/Real.sqrt C;rw [div_eq_mul_inv]
    have bp:0<B:=by
      have ap:0<α:=by linarith only [lo,pos]
      exact div_pos (mul_pos ap (sq_pos_of_pos rp)) mp
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/(m:ℝ))*(m:ℝ)/p.R^2=α;field_simp
    have Bu:B≤2*A:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (sq_nonneg p.R)) mp.le).trans (not_le.mp hot).le
    have bigV:100000≤v^(4+2*s):=(show 100000≤v by linarith only [Y.large,Y.order]).trans (by simpa only [pow_one] using pow_le_pow_right₀ v1 (show 1≤4+2*s by omega))
    have paidHeat:B≤400000*ThermalResolution.heat (v^(4+2*s)):=by
      change B≤2*ThermalResolution.heat (100000*v^(4+2*s)) at Bu
      linarith only [Bu,heat_scale bigV]
    have pay:((q.n:ℝ)*q.ε)*T*(1+2*B*g^2)≤1/1000:=pad_bill sp v1 ep C1 gc risk time paidHeat (by change _≤c-1+1;simpa only [sub_add_cancel] using trade)
    have tu:(T:ℝ)≤C^(s+3):=(time.trans (div_le_self (pow_nonneg vp.le _) (one_le_pow₀ (by norm_num:(1:ℝ)≤10)))).trans (pow_le_pow_left₀ vp.le room _)
    have half:2*p.ε<Real.log 2:=by
      have r:=le_mul_of_one_le_right (show 0≤65536*(m:ℝ)*p.ε by positivity) (one_le_pow₀ (n:=2+2*s) v1)
      have n1:1≤(m:ℝ):=by exact_mod_cast m.pos
      have b:=mul_le_mul_of_nonneg_right n1 ep.le
      change 65536*(m:ℝ)*p.ε*v^(2+2*s)≤1 at risk
      nlinarith only [r,risk,b,Real.log_two_gt_d9]
    obtain ⟨I,H⟩:=moderate (p:=q) (k:=4+2*s) (by change 4+2*s+1=5+2*s;omega) (by omega)
      (by change 100000≤c-1;linarith only [room,Y.large,Y.order]) gp' gc rp hg bp (mul_pos (by norm_num) ep) half T tp (short_log sp (large.trans room) tu) pay
    rw [step] at H
    exact ⟨I,H T le_rfl⟩
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticNestedPair
noncomputable section
set_option exponentiation.threshold 2048
lemma padded_budget {p:Params} {s:ℕ} (sp:0<s) (hn:(points s:ℕ)<p.n)
    (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (small:p.ε≤1/4) (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) :
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    let v:=min (c-1) ((c/E)^(1/((3*s+7:ℕ):ℝ)))
    (10:ℝ)^(400*s)≤v → (T:ℝ)≤v^(s+3)/divisor s →
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  intro c E v large time
  have Y:=Scale.fromCost sp large
  have vp:0<v:=by linarith only [Y.large,Y.order]
  have v1:1≤v:=by linarith only [Y.large,Y.order]
  have room:v≤c-1:=min_le_left ..
  have root:v≤(c/E)^(1/((3*s+7:ℕ):ℝ)):=min_le_right ..
  have cv:v≤c:=by linarith only [room]
  have c1:=v1.trans cv
  have lg:1≤1+Real.log c:=by linarith only [Real.log_nonneg c1]
  have epos:0<E:=mul_pos ep (zero_lt_one.trans_le lg)
  have x:0<c/E:=div_pos (vp.trans_le cv) epos
  have val:((c/E)^(1/((3*s+7:ℕ):ℝ)))^(3*s+7)=c/E:=by
    rw [one_div];exact Real.rpow_inv_natCast_pow x.le (by omega:3*s+7≠0)
  have ub:=mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ vp.le root _).trans_eq val) epos.le
  rw [div_mul_cancel₀ _ epos.ne'] at ub
  have trade:p.ε*v^(3*s+7)*(1+Real.log v)≤c:=by
    have k:=Real.log_le_log vp cv
    apply le_trans (mul_le_mul_of_nonneg_left (by linarith only [k]:1+Real.log v≤1+Real.log c) (by positivity))
    exact (show p.ε*v^(3*s+7)*(1+Real.log c)=v^(3*s+7)*E by dsimp only [E];ring).le.trans ub
  by_cases risk:65536*(points s:ℝ)*p.ε*v^(2+2*s)≤1
  · exact padded sp hn rp gp ep rfl large room risk trade η pos T tp time
  have no:=not_le.mp risk
  have smallProd:65536*(points s:ℝ)≤v^2:=by
    obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero sp.ne'
    have mem:10^9*(12*(4+4*(s:ℝ)))^2≤v:=by have d:power s≤v:=Y.tall.trans Y.order;rw [eq] at d ⊢;push_cast;exact (memory j).trans d
    change 65536*((5+2*s:ℕ):ℝ)≤v^2
    push_cast
    nlinarith only [mem,Nat.cast_nonneg (α:=ℝ) s,sq_nonneg (s:ℝ),show v≤v^2 by simpa only [pow_one] using pow_le_pow_right₀ v1 (show 1≤2 by decide)]
  have lay:=mul_le_mul_of_nonneg_right no.le (pow_nonneg vp.le (s+3))
  have scale:=mul_le_mul_of_nonneg_right smallProd (mul_nonneg ep.le (pow_nonneg vp.le ((2+2*s)+(s+3))))
  have align:v^2*(p.ε*v^((2+2*s)+(s+3)))=p.ε*v^(3*s+7):=by
    rw [show 3*s+7=2+((2+2*s)+(s+3)) by omega,pow_add v 2];ring
  rw [align,pow_add] at scale
  have u:=le_mul_of_one_le_right (show 0≤p.ε*v^(3*s+7) by positivity) (by linarith only [Real.log_nonneg v1]:1≤1+Real.log v)
  have spend:v^(s+3)≤c:=by nlinarith only [scale,lay,u,trade]
  have den:(10:ℝ)^7≤divisor s:=pow_le_pow_right₀ (by norm_num) (by omega)
  have cap:(T:ℝ)≤c/10^7:=time.trans (div_le_div₀ (zero_le_one.trans c1) spend (by norm_num) den)
  have cr:8≤p.R/p.γ:=by
    by_contra! bad
    have sq:=pow_le_pow_left₀ (div_nonneg rp.le gp.le) bad.le 2
    change c≤8^2 at sq
    nlinarith only [sq,cv,Y.large,Y.order]
  have g:p.γ/p.R≤1/8:=by
    rw [div_le_div_iff₀ rp (by norm_num)]
    linarith only [(le_div_iff₀ gp).mp cr]
  apply SeparableLogisticCoarseInstance.exists_coarse p (by change 5+2*s<(p.n:ℕ) at hn;omega) gp rp g
    (by linarith only [small,Real.log_two_gt_d9]) ep η pos T
  have loggap:1/4≤Real.log 2-p.ε:=by linarith only [small,Real.log_two_gt_d9]
  change (T:ℝ)≤(Real.log 2-p.ε)*c/1048576
  linarith only [cap,mul_le_mul_of_nonneg_left loggap (zero_le_one.trans c1)]
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
noncomputable section
set_option exponentiation.threshold 2048
lemma exact_budget {p:Params} {s:ℕ} (sp:0<s) (hn:(p.n:ℕ)=5+2*s)
    (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (below:p.ε<Real.log 2) (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T):
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    let h:=4+2*s
    (10:ℝ)^(400*s)≤c →
      T≤⌊min (c^(s+3)/divisor s) (1/(10^12*(p.n:ℝ)*h*c^(h-1)*E))⌋₊ →
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  intro c E h large paid
  have Y:=Scale.fromCost sp large
  have c1:1≤c:=by linarith only [Y.large,Y.order]
  have cp:=zero_lt_one.trans_le c1
  have nn:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have hp:0<(h:ℝ):=by exact_mod_cast (by dsimp only [h];omega:0<h)
  have lg:=Real.log_nonneg c1
  have ep':0<E:=mul_pos ep (by linarith only [lg])
  have K:0<divisor s:=by dsimp [divisor];positivity
  have both:=(Nat.cast_le.mpr paid).trans (Nat.floor_le (show 0≤min (c^(s+3)/divisor s) (1/(10^12*(p.n:ℝ)*h*c^(h-1)*E)) by positivity))
  have cap:(T:ℝ)<c^(s+3)/(10:ℝ)^(100*s*(s+5)+24):=(both.trans (min_le_left ..)).trans_lt
    (div_lt_div_of_pos_left (pow_pos cp _) (by positivity) (pow_lt_pow_right₀ (by norm_num) (show 100*s*(s+5)+24<100*s*(s+5)+25 by omega)))
  have cost:=(le_div_iff₀ (show 0<10^12*(p.n:ℝ)*h*c^(h-1)*E by positivity)).mp (both.trans (min_le_right ..))
  have h':h-1=3+2*s:=by dsimp only [h];omega
  rw [h'] at cost
  dsimp only [h,E] at cost
  push_cast at cost
  obtain ⟨I,miss⟩:=all_steps sp hn rp gp ep below rfl large η pos T tp cap (by push_cast;linarith only [cost])
  exact ⟨I,miss T le_rfl⟩

lemma budget {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (below:p.ε<Real.log 2)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T):
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    T≤(Finset.range (p.n:ℕ)).sup (fun j=>
      let s:=j+1
      let m:=5+2*s
      let h:=4+2*s
      let K:ℝ:=10^(100*s*(s+5)+25)
      if m=(p.n:ℕ) ∧ 10^(400*s)≤c then
        ⌊min (c^(s+3)/K) (1/(10^12*(m:ℝ)*h*c^(h-1)*E))⌋₊
      else
        let v:=min (c-1) ((c/E)^(1/((3*s+7:ℕ):ℝ)))
        if m<(p.n:ℕ) ∧ p.ε≤1/4 ∧ 10^(400*s)≤v then ⌊v^(s+3)/K⌋₊ else 0) →
      ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  intro c E paid
  obtain ⟨j,_,hit⟩:=(Finset.le_sup_iff (show ⊥<T from tp)).mp paid
  let s:=j+1
  have sp:0<s:=Nat.zero_lt_succ j
  dsimp only at hit
  split at hit
  next ok=>
    have exactN:5+2*s=(p.n:ℕ):=ok.1
    apply exact_budget sp exactN.symm rp gp ep below η pos T tp ok.2
    change T≤⌊min _ (1/(10^12*((p.n:ℕ):ℝ)*(4+2*s:ℕ)*c^((4+2*s)-1)*E))⌋₊
    rw [←exactN]
    exact hit
  next _=>
    split at hit
    next ok=>
      let v:=min (c-1) ((c/E)^(1/((3*s+7:ℕ):ℝ)))
      have vp:0<v:=by exact (by positivity : 0<(10:ℝ)^(400*(j+1))).trans_le ok.2.2
      have K:0<divisor s:=by dsimp [divisor];positivity
      have time:(T:ℝ)≤v^(s+3)/divisor s:=(Nat.cast_le.mpr hit).trans (Nat.floor_le (by positivity))
      exact padded_budget sp ok.1 rp gp ep ok.2.1 η pos T tp ok.2.2 time
    next _=>omega
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
