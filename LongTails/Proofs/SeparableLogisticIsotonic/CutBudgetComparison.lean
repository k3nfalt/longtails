import LongTails.Proofs.SeparableLogisticIsotonic.CutCalendarTransfer
import LongTails.Theorems.SeparableLogisticLossGDLowerBound
import LongTails.Theorems.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutBudgetComparison
noncomputable section
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticContactStep

lemma sampleFloor {p:Params} (ep:0<p.ε) (accuracy:p.ε≤1/512) (mass:(p.n:ℝ)*p.ε≤1)
    (large:512≤(p.n:ℕ)) (rp:0<p.R) (yp:0<p.γ) (sep:8*p.γ≤p.R) (c1:64≤(p.R/p.γ)^2):
    ⌊(p.R/p.γ)^2*(p.n:ℝ)/(2:ℝ)^18000⌋₊≤OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  have nn:0<n:=by dsimp [n];exact_mod_cast p.n.pos
  have cp:0<c:=by change 64≤c at c1;linarith only [c1]
  have ns:(p.n:ℕ)≠3:=by omega
  have nt:(p.n:ℕ)≠2:=by omega
  have cool:¬7*p.R≤10*p.γ:=by linarith only [sep,yp]
  have g:p.γ/p.R≤1/8:=by rw [div_le_iff₀ rp];linarith only [sep]
  have a:p.γ/p.R≤7/10:=by linarith only [g]
  unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  simp only [ns,nt,false_and,ite_false,cool]
  split
  next h =>
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left h.2.1 cp.le
  next _ =>
    split
    next _ =>
      apply Nat.floor_mono
      have big:n≤max 1 (max 0 (1-2/c)*Real.log (2/p.ε))/p.ε:=
        (le_div_iff₀ ep).mpr (mass.trans (le_max_left ..))
      have gap:1/2≤Real.log 2-p.ε:=by linarith only [Real.log_two_gt_d9,accuracy]
      have left:c/2≤max 0 (c-2):=by apply le_trans _ (le_max_right ..);change 64≤c at c1;linarith only [c1]
      change c*n/2^18000≤max 0 (c-2)*(Real.log 2-p.ε)*min n (max 1 (max 0 (1-2/c)*Real.log (2/p.ε))/p.ε)/2^40
      rw [min_eq_left big]
      have toll:c/4≤max 0 (c-2)*(Real.log 2-p.ε):=by
        nlinarith only [mul_le_mul left gap (by norm_num:0≤(1:ℝ)/2) (le_max_left 0 (c-2))]
      calc
        _ ≤ c*n/2^42 :=div_le_div_of_nonneg_left (mul_nonneg cp.le nn.le) (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
        _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_right toll nn.le]
    next _ =>
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_left ..)
      rw [ite_eq_left (And.intro large (And.intro accuracy a))]
      apply Nat.floor_mono
      have lg:1≤Real.log (2/p.ε):=by
        rw [Real.le_log_iff_exp_le (div_pos (by norm_num) ep),le_div_iff₀ ep]
        nlinarith only [mul_le_mul_of_nonneg_right (show Real.exp 1≤3 by linarith only [Real.exp_one_lt_d9]) ep.le,accuracy]
      have fit:n≤Real.log (2/p.ε)/p.ε:=(le_div_iff₀ ep).mpr (mass.trans lg)
      rw [min_eq_left fit]
      exact div_le_div_of_nonneg_left (mul_nonneg cp.le nn.le) (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
local notation "U(" p ")" => OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
local notation "B(" p ")" => OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)

lemma upper {p:Params} (c:ℝ) (ex:c=(p.R/p.γ)^2):
    U(p)≤⌈(2:ℝ)^35*(1+(p.n:ℝ)*c+c/(scale (p.n:ℝ) c p.ε*p.ε))⌉₊:=by
  subst c;exact (min_le_right ..).trans (min_le_left ..)

lemma shifted {p:Params} {z v c:ℝ} (lz:z=Real.log (p.n:ℝ)) (eq:v=min z (-Real.log p.ε/3))
    (ex:c=(p.R/p.γ)^2) (base:10000000000≤z ∧ 2147483648*z≤c ∧ c≤2*z^4)
    (win:10000000000≤v ∧ 8589934592*v≤c ∧ c≤2*v^4 ∧ 2*z≤ -Real.log p.ε ∧ -Real.log p.ε≤6*z)
    (thin:c<v^2):
    let K:ℕ:=if 3*z≤ -Real.log p.ε then 24 else 169
    let u:=c-CalendarPitch.spare v c
    u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*v^4868)≤(B(p):ℝ)+1:=by
  intro K u
  have take:⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*v^4868)⌋₊≤B(p):=by
    unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
    dsimp only
    apply le_trans _ (le_max_right ..)
    rw [show (10:ℝ)^10=10000000000 by norm_num,show (2:ℝ)^31=2147483648 by norm_num,
      show (2:ℝ)^33=8589934592 by norm_num,←ex,←lz,←eq,ite_eq_left base]
    apply le_trans _ (le_max_right ..)
    rw [ite_eq_left win,ite_eq_right thin.not_ge]
    have keep {old fresh : ℕ} (gate : Prop) [Decidable gate] : old≤(if gate then max old fresh else old) := by
      split
      · exact le_max_left ..
      · exact le_rfl
    apply le_trans _ (keep _)
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (pow_nonneg (by linarith only [win.1]) _))
    apply le_trans _ (le_max_right ..)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply le_trans _ (le_max_left ..)
    have non:0≤c:=by linarith only [win.2.1,win.1]
    have fee:CalendarPitch.spare v c=min (min (min (1024*v/RadixReserve.width v c) (4096*c^(2/3:ℝ)))
      (2^62*c^(6/11:ℝ))) (2^96*Real.sqrt c):=by
      simp only [CalendarPitch.spare_form,CalendarPitch.pilotSpare,CalendarPitch.power non,min_assoc]
    dsimp only [u];rw [fee];exact le_rfl
  have b:((⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*v^4868)⌋₊:ℕ):ℝ)≤B(p):=by exact_mod_cast take
  linarith only [b,Nat.lt_floor_add_one (u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*v^4868))]

lemma auxiliaryWindow {p:Params} {z v c:ℝ} (lz:z=Real.log (p.n:ℝ)) (eq:v=min z (-Real.log p.ε/3))
    (big:10000000000≤v) (low:8589934592*v≤c) (top:c≤2*v^4)
    (left:2*z≤ -Real.log p.ε) (right:-Real.log p.ε≤6*z) (ep:0<p.ε):
    CalendarNumbers.Window (Real.exp v) c p.ε v ∧ scale (p.n:ℝ) c p.ε≤1024*scale (Real.exp v) c p.ε ∧
    (p.n:ℝ)^2*p.ε≤1:=by
  have zp:0≤v:=by linarith only [big]
  have c1:1≤c:=by linarith only [low,big]
  have vl:v≤z:=eq ▸ min_le_left ..
  have v3:v≤ -Real.log p.ε/3:=eq ▸ min_le_right ..
  have vr:-Real.log p.ε≤6*v:=by
    rw [eq,mul_min_of_nonneg _ _ (by norm_num:0≤(6:ℝ))]
    exact le_min right (by linarith only [left,vl,zp])
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have mn:Real.exp v≤(p.n:ℝ):=by simpa only [lz,Real.exp_log np] using Real.exp_le_exp.mpr vl
  have acc:(p.n:ℝ)^2*p.ε≤1:=by
    rw [←Real.exp_log np,←Real.exp_nat_mul,←Real.exp_log ep,←Real.exp_add,Real.exp_le_one_iff]
    simpa only [Real.log_exp,Nat.cast_ofNat,←lz] using (show 2*Real.log (p.n:ℝ)+Real.log p.ε≤0 by linarith only [left,lz])
  exact ⟨⟨big,(Real.log_exp _).symm,Real.exp_pos _,ep,by linarith only [v3],vr,
    by linarith only [low,zp],top⟩,(VirtualPopulation.crossings (Real.one_le_exp zp) mn c1 ep acc).2,acc⟩
lemma sampleInputs {p:Params} {z c:ℝ} (lz:z=Real.log (p.n:ℝ)) (ex:c=(p.R/p.γ)^2)
    (big:10000000000≤z) (cf:64≤c) (ep:0<p.ε) (rp:0<p.R) (yp:0<p.γ) (acc:(p.n:ℝ)^2*p.ε≤1):
    (p.n:ℝ)*c≤(2:ℝ)^18000*((B(p):ℝ)+1):=by
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have pop:=Real.log_le_sub_one_of_pos np
  have nn:(512:ℝ)≤p.n:=by linarith only [big,pop,lz]
  have n1:(1:ℝ)≤p.n:=by linarith only [nn]
  have mass:(p.n:ℝ)*p.ε≤1:=by
    have t:=mul_le_mul_of_nonneg_left n1 np.le
    nlinarith only [mul_le_mul_of_nonneg_right t ep.le,acc]
  have accuracy:p.ε≤1/512:=by nlinarith only [mass,mul_le_mul_of_nonneg_right nn ep.le]
  have sep:8*p.γ≤p.R:=by
    have ratio:8≤p.R/p.γ:=by
      apply le_of_sq_le_sq _ (div_nonneg rp.le yp.le)
      rw [←ex];linarith only [cf]
    exact (le_div_iff₀ yp).mp ratio
  have h:=sampleFloor ep accuracy mass (by exact_mod_cast nn) rp yp sep (ex ▸ cf)
  rw [←ex] at h
  have cast:= (Nat.cast_le (α:=ℝ)).mpr h
  have f: c*(p.n:ℝ)/2^18000≤(B(p):ℝ)+1:=by
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add cast le_rfl)
  have result:=(div_le_iff₀ (by positivity:0<(2:ℝ)^18000)).mp f
  simpa only [mul_comm] using result

private lemma sumBound {a b t J:ℝ} (top:t≤2^35*(1+a+b)+1) (left:a≤J) (right:b≤J) (one:1≤J):
    t≤2^40*J:=by linarith only [top,left,right,one]

lemma budgetRatio {p:Params} {z v c:ℝ} (lz:z=Real.log (p.n:ℝ)) (eq:v=min z (-Real.log p.ε/3))
    (ex:c=(p.R/p.γ)^2) (base:10000000000≤z ∧ 2147483648*z≤c ∧ c≤2*z^4)
    (win:10000000000≤v ∧ 8589934592*v≤c ∧ c≤2*v^4 ∧ 2*z≤ -Real.log p.ε ∧ -Real.log p.ε≤6*z)
    (thin:c<v^2) (ep:0<p.ε) (rp:0<p.R) (yp:0<p.γ):
    (U(p):ℝ)≤(2:ℝ)^18040*(c+4)^5*v^4868*Real.exp (2^122*(v*Real.sqrt v)/c)*((B(p):ℝ)+1):=by
  let n:ℝ:=p.n
  let u:=c-CalendarPitch.spare v c
  let h:=scale n c p.ε
  let g:=scale n u p.ε
  let K:ℕ:=if 3*z≤ -Real.log p.ε then 24 else 169
  let E:=Real.exp (2^122*(v*Real.sqrt v)/c)
  let F:=(c+4)^5*E
  let M:=(B(p):ℝ)+1
  have np:0<n:=by dsimp [n];exact_mod_cast p.n.pos
  have nn:1≤n:=by dsimp [n];exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have c64:64≤c:=by linarith only [base.1,base.2.1]
  have c1:1≤c:=by linarith only [c64]
  have cp:=zero_lt_one.trans_le c1
  have v1:1≤v:=by linarith only [win.1]
  have vp:=zero_lt_one.trans_le v1
  obtain ⟨X,cover,acc⟩:=auxiliaryWindow lz eq win.1 win.2.1 win.2.2.1 win.2.2.2.1 win.2.2.2.2 ep
  have sample:=sampleInputs lz ex base.1 c64 ep rp yp acc
  change n*c≤(2:ℝ)^18000*M at sample
  have Hp:=np.trans_le (Balance.crossing nn c1 ep).1
  have price:=CalendarPitch.prices win.1 win.2.1
  have uf:1≤u:=by dsimp only [u];linarith only [price.2.2.1,win.1]
  have twice:c≤2*u:=by dsimp only [u];linarith only [price.2.1]
  have Gp:=np.trans_le (Balance.crossing nn uf ep).1
  have e1:1≤E:=Real.one_le_exp (by positivity)
  have pow1:1≤(c+4)^5:=one_le_pow₀ (by linarith only [c1])
  have f1:1≤F:=one_le_mul_of_one_le_of_one_le pow1 e1
  have vpow:=one_le_pow₀ (n:=4868) v1
  have m1:1≤M:=by dsimp [M];linarith only [Nat.cast_nonneg (α:=ℝ) (B(p))]
  have kcap:(2:ℝ)^K≤2^169:=pow_le_pow_right₀ (by norm_num) (by dsimp [K];split <;> decide)
  have sh:=CutCalendarTransfer.shallow X nn cover win.2.1
  change g≤2^25*(c+4)^5*E*h at sh
  have ctime:c/(h*p.ε)≤2^26*F*(u/(g*p.ε)):=by
    rw [div_le_iff₀ (mul_pos Hp ep)]
    have uu: u/(g*p.ε)*(g*p.ε)=u:=div_mul_cancel₀ _ (mul_pos Gp ep).ne'
    have cmp:=mul_le_mul_of_nonneg_right sh (show 0≤2*p.ε*(u/(g*p.ε)) by positivity)
    dsimp only [F];nlinarith only [uu,twice,cmp]
  have low:=shifted lz eq ex base win thin
  change u/(g*p.ε)/8/(2^K*v^4868)≤M at low
  have price':= (div_le_iff₀ (mul_pos (pow_pos (by norm_num:(0:ℝ)<2) K) (pow_pos vp _))).mp low
  have U1:u/(g*p.ε)≤(2:ℝ)^172*(v^4868*M):=by
    have nc:=mul_le_mul_of_nonneg_right kcap (show 0≤8*v^4868*M by positivity)
    linarith only [nc,price']
  let P:=F*(v^4868*M)
  have more:1≤P:=one_le_mul_of_one_le_of_one_le f1 (one_le_mul_of_one_le_of_one_le vpow m1)
  have grow:M≤P:=by
    dsimp only [P];exact (le_mul_of_one_le_left (zero_le_one.trans m1) vpow).trans
      (le_mul_of_one_le_left (by positivity) f1)
  have total:c/(h*p.ε)≤(2:ℝ)^198*P:=by
    have price'' := mul_le_mul_of_nonneg_left U1 (show 0≤(2:ℝ)^26*F by positivity)
    dsimp only [P];nlinarith only [ctime,price'']
  have fix:(2:ℝ)^198≤2^18000:=pow_le_pow_right₀ (by norm_num) (by decide)
  have two:1≤(2:ℝ)^18000:=one_le_pow₀ (by norm_num)
  have seen:= (Nat.cast_le (α:=ℝ)).mpr (upper (p:=p) c ex)
  have top:((U(p)):ℝ)≤2^35*(1+n*c+c/(h*p.ε))+1:=seen.trans (Nat.ceil_lt_add_one (by positivity)).le
  have nc:n*c≤(2:ℝ)^18000*P:=sample.trans (mul_le_mul_of_nonneg_left grow (by positivity))
  have drift:=total.trans (mul_le_mul_of_nonneg_right fix (zero_le_one.trans more))
  have H:1≤(2:ℝ)^18000*P:=one_le_mul_of_one_le_of_one_le two more
  have bound:=sumBound top nc drift H
  rw [←mul_assoc,←pow_add] at bound
  convert bound using 1
  dsimp only [P,F,M,E];ac_rfl
lemma deepShifted {p:Params} {z Z c:ℝ} {d:ℕ} (Y:CalendarDepth.Window (p.n:ℝ) c p.ε z Z d)
    (ex:c=(p.R/p.γ)^2) (strict:6*z<4*Z) (depth:d=⌈Real.log (32*Z/z)/Real.log 2⌉₊)
    (low:17179869184*((2:ℝ)^d)^2*Z≤c) (cap:c≤Z^2):
    let Q:=(2:ℝ)^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)
    1/(Q*scale (p.n:ℝ) (CalendarDepth.subPrice Z c d) p.ε*p.ε)≤(B(p):ℝ)+1:=by
  intro Q
  have zero:0≤z:=by linarith only [Y.large]
  obtain ⟨big,_,zZ,_,_,cf,_,_⟩:=CalendarDepth.basic Y
  have zp:0<Z:=by linarith only [big]
  have ep:=Y.acc
  have positive (w:ℝ):0<scale (p.n:ℝ) w p.ε:=mul_pos (pow_pos (by norm_num) _) Y.pop
  have denom:0<Q:=by dsimp [Q];positivity
  have base:10000000000≤z ∧ 2147483648*z≤c ∧ c≤2*z^4:=
    ⟨Y.large,by linarith only [cf,zZ],Y.top⟩
  have high:¬(10000000000≤min z (-Real.log p.ε/3) ∧ 8589934592*min z (-Real.log p.ε/3)≤c ∧
    c≤2*(min z (-Real.log p.ε/3))^4 ∧ 2*z≤ -Real.log p.ε ∧ -Real.log p.ε≤6*z):=by
    intro h;linarith only [h.2.2.2.2,Y.precision,strict]
  have active:6*z<4*Z ∧ 2^34*((2:ℝ)^d)^2*Z≤c ∧ 2^50*(10:ℝ)^d*Real.log Z≤z:=by
    exact ⟨strict,by convert low using 1;norm_num,by convert Y.size using 1;norm_num⟩
  have Zform: -Real.log p.ε/4=Z:=by linarith only [Y.precision]
  have fee:CalendarDepth.tariff Z c=min (min (min (128*Z/RadixReserve.width Z c) (1024*c^(2/3:ℝ)))
      (2^60*c^(6/11:ℝ))) (2^94*Real.sqrt c):=by
    have cn:0≤c:=by linarith only [cf,big]
    simp only [CalendarDepth.tariff,CalendarPitch.power cn,min_assoc]
  have count:⌊1/(Q*scale (p.n:ℝ) (CalendarDepth.subPrice Z c d) p.ε*p.ε)⌋₊≤B(p):=by
    unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
    dsimp only
    apply le_trans _ (le_max_right ..)
    rw [show (10:ℝ)^10=10000000000 by norm_num,show (2:ℝ)^31=2147483648 by norm_num,
      show (2:ℝ)^33=8589934592 by norm_num,←ex,←Y.log,ite_eq_left base]
    apply le_trans _ (le_max_right ..)
    rw [ite_eq_right high,Zform,←depth,ite_eq_left active,ite_eq_left cap]
    apply Nat.floor_mono
    rw [CalendarDepth.subPrice,fee]
    have cast:((2^d:ℕ):ℝ)=(2:ℝ)^d:=by push_cast;rfl
    rw [←cast]
    apply one_div_le_one_div_of_le
    · apply mul_pos _ ep
      apply mul_pos denom
      split
      · apply lt_min _ (positive _)
        exact lt_min (mul_pos (pow_pos (by norm_num) _) (positive c))
          (lt_min (positive _) (lt_min (positive _) (positive _)))
      · exact lt_min (mul_pos (pow_pos (by norm_num) _) (positive c))
          (lt_min (positive _) (lt_min (positive _) (positive _)))
    · apply mul_le_mul_of_nonneg_right _ ep.le
      apply mul_le_mul_of_nonneg_left _ denom.le
      split
      · exact (min_le_left ..).trans ((min_le_right ..).trans (min_le_left ..))
      · exact (min_le_right ..).trans (min_le_left ..)
  exact (Nat.lt_floor_add_one _).le.trans (add_le_add ((Nat.cast_le (α:=ℝ)).mpr count) le_rfl)

lemma deepBudgetRatio {p:Params} {z Z c:ℝ} {d:ℕ} (Y:CalendarDepth.Window (p.n:ℝ) c p.ε z Z d)
    (ex:c=(p.R/p.γ)^2) (strict:6*z<4*Z) (depth:d=⌈Real.log (32*Z/z)/Real.log 2⌉₊)
    (low:17179869184*((2:ℝ)^d)^2*Z≤c) (cap:c≤Z^2):
    let Q:=(2:ℝ)^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)
    (U(p):ℝ)≤(2:ℝ)^63*c*(c+4)^5*Q*Real.exp (2^(120+d)*(Z*Real.sqrt Z)/c)*((B(p):ℝ)+1):=by
  intro Q
  let h:=scale (p.n:ℝ) c p.ε
  let u:=CalendarDepth.subPrice Z c d
  let g:=scale (p.n:ℝ) u p.ε
  let E:=Real.exp (2^(120+d)*(Z*Real.sqrt Z)/c)
  let X:=c/(h*p.ε)
  have cp:0<c:=by linarith only [(CalendarDepth.basic Y).1,(CalendarDepth.basic Y).2.2.2.2.2.1]
  have hp:0<h:=mul_pos (pow_pos (by norm_num) _) Y.pop
  have gp:0<g:=mul_pos (pow_pos (by norm_num) _) Y.pop
  have zp:0<Z:=by linarith only [(CalendarDepth.basic Y).1]
  have qp:0<Q:=by dsimp [Q];positivity
  have ep:=Y.acc
  have result:=CalendarDepth.comparison Y
  change 1≤X ∧ 1+(p.n:ℝ)*c+X≤4*X ∧ _ at result
  have ceil:=((Nat.cast_le (α:=ℝ)).mpr (upper (p:=p) c ex)).trans (Nat.ceil_lt_add_one (by positivity)).le
  change (U(p):ℝ)≤2^35*(1+(p.n:ℝ)*c+X)+1 at ceil
  have tag:(U(p):ℝ)≤2^38*X:=by linarith only [result.1,result.2.1,ceil]
  have physical:=CutCalendarTransfer.deep Y low
  change g≤2^25*(c+4)^5*E*h at physical
  have bill:=deepShifted Y ex strict depth low cap
  change 1/(Q*g*p.ε)≤(B(p):ℝ)+1 at bill
  have ratio:X≤2^25*c*(c+4)^5*Q*E*(1/(Q*g*p.ε)):=by
    dsimp only [X];rw [mul_one_div,div_le_div_iff₀ (mul_pos hp ep) (mul_pos (mul_pos qp gp) ep)]
    nlinarith only [mul_le_mul_of_nonneg_right physical (mul_nonneg (mul_pos cp qp).le ep.le)]
  have lifted:=mul_le_mul_of_nonneg_left bill (by positivity:0≤2^25*c*(c+4)^5*Q*E)
  have endp:=tag.trans (mul_le_mul_of_nonneg_left (ratio.trans lifted) (by positivity))
  convert endp using 1;ring
end
end LongTails.Proofs.SeparableLogisticIsotonic.CutBudgetComparison
