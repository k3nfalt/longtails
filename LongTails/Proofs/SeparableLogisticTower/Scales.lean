import LongTails.Proofs.SeparableLogisticTower.Execution

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section
set_option exponentiation.threshold 2048

def power (s:ℕ):ℝ:=(10^200:ℝ)^s
def price (v:ℝ) (j:ℕ):=v*power (j+1)
lemma power_big {s:ℕ} (pos:0<s):(10:ℝ)^200≤power s:=by
  simpa only [power,pow_one] using pow_le_pow_right₀ (by norm_num:1≤(10:ℝ)^200) (show 1≤s by omega)

lemma memory (s:ℕ):10^9*(12*(4+4*((s:ℝ)+1)))^2≤power (s+1):=by
  induction s with
  | zero=>norm_num [power]
  | succ s ih=>
    rw [power,pow_succ]
    change _≤power (s+1)*10^200
    push_cast
    have bound:10^9*(12*(4+4*((s:ℝ)+1+1)))^2≤4*(10^9*(12*(4+4*((s:ℝ)+1)))^2):=by nlinarith only [Nat.cast_nonneg (α:=ℝ) s,sq_nonneg (s:ℝ)]
    have p:0<power (s+1):=by dsimp [power];positivity
    nlinarith only [bound,ih,p]

structure Scale (s:ℕ) (v d:ℝ):Prop where
  more:0<s
  tall:power s≤v
  full:v*power s=d

variable {s:ℕ} {v d:ℝ}
lemma Scale.large (Y:Scale s v d):10^100≤v:=by linarith only [power_big Y.more,Y.tall]
lemma Scale.order (Y:Scale s v d): v≤d:=by
  rw [←Y.full];exact le_mul_of_one_le_right (by linarith only [Y.large]) (by linarith only [power_big Y.more])

lemma Scale.geometry (Y:Scale s v d) {N:ℤ} (lo:v≤10^9*(N:ℝ)) (hi:(N:ℝ)≤v):
    let S:=launchMass N
    (12*(4+4*s))^2≤N.toNat ∧ (N.toNat:ℝ)≤S ∧ 4≤S ∧ d≤(N.toNat:ℝ)^6 ∧
      ∀j<s,1000≤price v j ∧ price v j≤d ∧ S+j≤d:=by
  intro S
  have ineq:(10:ℝ)^91≤N:=by linarith only [Y.large,lo]
  have np:0≤(N:ℝ):=by linarith only [ineq]
  have ni:0≤N:=by exact_mod_cast np
  have cast:(N.toNat:ℝ)=(N:ℝ):=by exact_mod_cast Int.toNat_of_nonneg ni
  have N4:100000≤N:=by exact_mod_cast (by linarith only [ineq]: (100000:ℝ)≤N)
  have cap:=launchMass_bounds (N:=N) (by omega)
  change 8*(N:ℝ)≤S ∧ S≤10*(N:ℝ) at cap
  have rad:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^91) ineq 4
  have square:v^2≤(10^9*(N:ℝ))^2:=pow_le_pow_left₀ (by linarith only [Y.large]) lo 2
  have d6:d≤(N:ℝ)^6:=by
    have d2:=mul_le_mul_of_nonneg_left Y.tall (by linarith only [Y.large]:0≤v)
    rw [Y.full] at d2
    nlinarith only [mul_le_mul_of_nonneg_right rad (sq_nonneg (N:ℝ)),square,d2,sq_nonneg (N:ℝ)]
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero Y.more.ne'
  have mem:10^9*(12*(4+4*(s:ℝ)))^2≤v:=by
    rw [hk] at Y ⊢;push_cast;exact (memory k).trans Y.tall
  have max:(12*(4+4*(s:ℝ)))^2≤(N:ℝ):=by linarith only [mem,lo]
  have nat:(12*(4+4*s))^2≤N.toNat:=by exact_mod_cast (max.trans_eq cast.symm)
  refine ⟨nat,by rw [cast];linarith only [cap.1,ineq],by linarith only [cap.1,ineq],by rwa [cast],?_⟩
  intro j js
  have up:power (j+1)≤power s:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤10^200) js
  have v0:0<v:=by linarith only [Y.large]
  have v1:1≤v:=by linarith only [Y.large]
  have base:=power_big (show 0<j+1 by omega)
  have cost:price v j≤d:=Y.full ▸ mul_le_mul_of_nonneg_left up v0.le
  have jm:(j:ℝ)≤s:=by exact_mod_cast js.le
  have size:(s:ℝ)≤(N:ℝ):=by nlinarith only [max,Nat.cast_nonneg (α:=ℝ) s,sq_nonneg (s:ℝ)]
  have shelf:=mul_le_mul_of_nonneg_left (power_big Y.more) v0.le
  rw [Y.full] at shelf
  refine ⟨?_,cost,by nlinarith only [shelf,cap.2,hi,jm,size,v0]⟩
  change 1000≤v*power (j+1)
  nlinarith only [mul_le_mul_of_nonneg_left base v0.le,v1]

def shaped {v:ℝ} (w:CalendarSize v v) (s:ℕ) (d B:ℝ):Five where
  K:=epochs w.δ
  P:=pairs w.δ 16384
  N:=w.N
  b:=w.burn
  v:=v
  δ:=w.δ
  r:=w.r
  τ:=noise w.δ 16384
  Q:=Shooting.resolution v v
  B:=B
  H:=d^(4+4*s+6)
  d:=d
  depth:=s
  price:=price v
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
noncomputable section
set_option exponentiation.threshold 2048

lemma grid_power (s:ℕ):power s=(10:ℝ)^(200*s):=(pow_mul 10 200 s).symm

lemma grid_product (v:ℝ) (s:ℕ):(∏j∈Finset.range s,price v j)=v^s*(10:ℝ)^(100*s*(s+1)):=by
  induction s with
  | zero=>simp
  | succ s ih=>
    rw [Finset.prod_range_succ,ih,price,grid_power,pow_succ v]
    rw [show 100*(s+1)*(s+1+1)=100*s*(s+1)+200*(s+1) by ring,pow_add]
    ring

lemma duration {s:ℕ} {v d:ℝ} (Y:Scale s v d):
    d^(s+3)/(10:ℝ)^(100*s*(s+5)+24)=(v^3/10^24)*(∏j∈Finset.range s,price v j):=by
  rw [←Y.full,grid_power,grid_product,mul_pow,←pow_mul]
  apply (div_eq_iff (by positivity : (10:ℝ)^(100*s*(s+5)+24)≠0)).mpr
  rw [show v^(s+3)=v^s*v^3 from pow_add ..]
  have te:(10:ℝ)^(100*s*(s+1)) * 10^(100*s*(s+5)+24) = 10^((200*s)*(s+3))*10^24:=by
    rw [←pow_add,←pow_add]
    congr 1;ring
  linear_combination -(v^s*v^3/10^24)*te

lemma Scale.fromCost {s:ℕ} {d:ℝ} (more:0<s) (size:(10:ℝ)^(400*s)≤d):
    Scale s (d/power s) d:=by
  have p:0<power s:=by dsimp [power];positivity
  refine ⟨more,(le_div_iff₀ p).mpr ?_,div_mul_cancel₀ _ p.ne'⟩
  rw [grid_power,←pow_add,show 200*s+200*s=400*s by ring];exact size

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section
set_option exponentiation.threshold 2048
variable {s:ℕ} {v d B:ℝ}
lemma shaped_ready (Y:Scale s v d) (w:CalendarSize v v) (burn:(w.burn:ℝ)≤24*(w.N:ℝ)+10)
    (nv:(w.N:ℝ)≤v) (vn:v≤10^9*(w.N:ℝ)) (hot:ThermalResolution.heat (d^(4+4*s+6))≤B):
    ReadyFive (shaped w s d B) ∧ ((v^3/10^24)≤((shaped w s d B).layout.C:ℝ)):=by
  let e:=shaped w s d B
  let q:=price v 0
  have large:=Y.large
  have vp:0<v:=by linarith only [large]
  have qc:q=10^200*v:=by dsimp [q,price,power];ring
  have vq:v≤q:=by rw [qc];linarith only [vp]
  have dp:1≤d:=by linarith only [Y.order,large]
  have kp:0<epochs w.δ:=by
    by_contra! lo
    have r:=(SeparableLogisticThreeSampleTime.rounds w.scale.core.pos w.scale.core.tiny).1
    rw [Nat.le_zero.mp lo] at r;norm_num at r
  have pp:0<pairs w.δ 16384:=by dsimp only [pairs];exact Nat.ceil_pos.mpr (by positivity [w.scale.core.pos])
  have life:=liftedTime large vq w burn nv pp
  obtain ⟨mem,age,four,top,stocks⟩:=Y.geometry vn nv
  have qd:q≤d:=(stocks 0 Y.more).2.1
  have physical:ThermalResolution.heat (resolution q)≤B:=by
    apply le_trans _ hot
    have le:q^12≤d^(4+4*s+6):=(pow_le_pow_left₀ (vp.le.trans vq) qd _).trans (pow_le_pow_right₀ dp (by have:=Y.more;omega))
    change ThermalResolution.heat (q^12)≤ThermalResolution.heat (d^(4+4*s+6))
    apply mul_le_mul le _ _ (pow_nonneg (zero_le_one.trans dp) _)
    · have v:=Real.log_le_log (pow_pos (vp.trans_le vq) _) le;linarith only [v]
    · linarith only [Real.log_nonneg (one_le_pow₀ (n:=12) (by linarith only [large,vq]:1≤q))]
  have seed:SeparableLogisticPairExtension.Family.Parameters e.δ e.r e.v (e.price 0) e.B e.τ e.Q e.N e.b e.K e.P:=
    ⟨w.scale,large,qc.ge,vn,nv,kp,pp,physical,rfl,w.high,life.2.2⟩
  have cast:(w.N.toNat:ℝ)=(w.N:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (by have:=w.integer;omega)
  have pos:0<e.layout.C:=by
    have t:0<(e.layout.C:ℝ):=lt_of_lt_of_le (by positivity : 0<v^3/10^24) life.1
    exact_mod_cast t
  have phys:Physical e.layout:=by
    refine ⟨?_,four,?_,age,?_,top,mem,stocks,?_,pos,?_⟩
    · change 10^6≤d;linarith only [Y.order,large]
    · change 1000≤w.N.toNat;have:=w.integer;omega
    · change (w.N.toNat:ℝ)≤d;rw [cast];exact nv.trans Y.order
    · intro j _
      change 10^12*price v j≤price v (j+1)
      have p:0<price v j:=by dsimp [price,power];positivity
      have eq:price v (j+1)=price v j*10^200:=by dsimp only [price,power];rw [pow_succ (10^200:ℝ) (j+1)];ring
      rw [eq];linarith only [p]
    · exact strictMono_nat_of_lt_succ (fun h=>(Dates.gap e.b e.P e.J h seed.jp seed.pp).1)
  exact ⟨⟨seed,phys,Y.order,le_rfl,hot⟩,life.1⟩

lemma horizon_product (e:Five) (Z:ReadyFive e) (nonempty:0<e.depth):
    (e.layout.C:ℝ)*(∏j∈Finset.range e.depth,e.price j)≤(e.layout.stop:ℝ):=by
  have pos(j:ℕ)(jr:j<e.depth):0<e.layout.J j:=Nat.ceil_pos.mpr (by change 0<9*e.layout.q j/5;have pp:1000≤e.layout.q j:=(Z.physics.sched j jr).1;linarith only [pp])
  have cal:clock e.layout.f e.layout.J e.depth (blocks e.layout.C e.layout.J e.depth)=
      e.layout.f e.layout.C+e.layout.C*extraDays e.layout.J e.depth:=by rw [blocks_eq,root_boundary _ _ _ _ pos]
  have factor:massFactor e.layout.J e.depth≤extraDays e.layout.J e.depth:=by
    obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero nonempty.ne'
    rw [eq,extraDays];exact Nat.le_add_left ..
  have bound:e.layout.C*massFactor e.layout.J e.depth≤e.layout.stop:=by
    change _≤clock e.layout.f e.layout.J e.depth (blocks e.layout.C e.layout.J e.depth)
    rw [cal];exact (Nat.mul_le_mul_left _ factor).trans (Nat.le_add_left ..)
  have many(j:ℕ)(jc:j≤e.depth):(∏k∈Finset.range j,e.price k)≤(massFactor e.layout.J j:ℝ):=by
    induction j with
    | zero=>simp [massFactor,blocks]
    | succ j ih=>
      rw [Finset.prod_range_succ,factor_succ,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      have pr:1000≤e.price j:=(Z.physics.sched j jc).1
      have t:9*e.price j/5≤(e.layout.J j:ℝ):=Nat.le_ceil _
      exact mul_le_mul (ih (by omega)) (by linarith only [t,pr]) (by linarith only [pr]) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (many _ le_rfl) (Nat.cast_nonneg _)).trans (by exact_mod_cast bound)
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
set_option exponentiation.threshold 2048
lemma high {p:Params} {s:ℕ} (nonempty:0<s) (hn:(p.n:ℕ)=5+2*s) {d g B:ℝ} (big:(10:ℝ)^(400*s)≤d)
    (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:d*g^2=1)
    (risk:(p.n:ℝ)*p.ε<1/d^(4+4*s)) (hot:ThermalResolution.heat (d^(4+4*s+6))≤B)
    (T:ℕ) (time:(T:ℝ)<d^(s+3)/(10:ℝ)^(100*s*(s+5)+24)):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[t] 0):=by
  let v:=d/power s
  have Y:Scale s v d:=Scale.fromCost nonempty big
  obtain ⟨w,len,nv,vn⟩:=chooseCalendarAt Y.large (le_refl v)
  obtain ⟨Z,mass⟩:=shaped_ready Y w len nv vn hot
  let e:=shaped w s d B
  have end':(T:ℝ)<(e.layout.stop:ℝ):=by
    have cost:=horizon_product e Z nonempty
    have pos:0≤∏j∈Finset.range s,price v j:=by
      apply Finset.prod_nonneg
      intro i _
      change 0≤v*power (i+1)
      exact mul_nonneg (by linarith only [Y.large]) (by dsimp [power];positivity)
    rw [duration Y] at time
    exact time.trans_le ((mul_le_mul_of_nonneg_right mass pos).trans cost)
  obtain ⟨x,A⟩:=Z.create ⟨w.odd,w.term,w.live⟩
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nonempty.ne'
  have price':e.price l=d:=Y.full
  have ids:(p.n:ℕ)=countRows 5 (l+1):=hn.trans (rows_formula _ _).symm
  exact missDepth (base:=e) (l:=l) A ids gp rp actual (by change e.price l*g^2=1;rw [price'];exact fee) risk T (Nat.cast_lt.mp end')
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
