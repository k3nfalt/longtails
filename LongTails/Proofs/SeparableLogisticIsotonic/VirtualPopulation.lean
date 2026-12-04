import LongTails.Proofs.SeparableLogisticIsotonic.CalendarDeep
import LongTails.Proofs.SeparableLogisticIsotonic.RowCapacity
namespace LongTails.Proofs.SeparableLogisticIsotonic.VirtualPopulation
open CalendarNumbers CalendarPrice CalendarSource CutTree LogisticRenewal.Thermal
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section
attribute [local instance] Bank.ng Bank.ip Bank.fd Bank.ft Bank.di

lemma population {n h ε:ℝ} (ep:0<ε) (hp:0<h) (acc:n^2*ε≤1)
    (lower:1≤131072*h^2*ε):n≤512*h:=by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hp.le)
  have comp:n^2≤131072*h^2:=le_of_mul_le_mul_right (acc.trans lower) ep
  nlinarith only [comp,sq_nonneg h]

lemma crossings {m n v ε:ℝ} (one:1≤m) (mn:m≤n) (vp:1≤v) (ep:0<ε) (acc:n^2*ε≤1):
    scale m v ε≤2*scale n v ε ∧ scale n v ε≤1024*scale m v ε:=by
  obtain ⟨hm,hit,_⟩:=Balance.crossing one vp ep
  obtain ⟨hn,reach,_⟩:=Balance.crossing (one.trans mn) vp ep
  have pos:0<scale m v ε:=(zero_lt_one.trans_le one).trans_le hm
  have bound:=population ep pos acc (CrossoverSize.low one vp ep)
  have grow:scale m v ε≤512*scale m v ε:=by linarith only [pos.le]
  refine ⟨PrecisionInterior.trial one vp ep (mn.trans hn) reach,?_⟩
  have shifted:=PrecisionInterior.trial (one.trans mn) vp ep bound (hit.trans
    (CutDyadic.weighted_mono pos grow ep (zero_le_one.trans vp)))
  linarith only [shifted]

lemma shifted {m n z C ε:ℝ} (X:Window m C ε z) (one:1≤m) (mn:m≤n) (acc:n^2*ε≤1)
    (low:8589934592*z≤C) (cap:C≤z^2):
    scale n (C-CalendarPitch.spare z C) ε≤8192*Real.exp (CalendarPitch.comparison z C)*scale n C ε:=by
  have cf:1≤C:=by linarith only [X.floor,X.large]
  have size:= (CalendarPitch.prices X.large low).2.2.1
  have left:1≤C-CalendarPitch.spare z C:=by linarith only [size,X.large]
  have x:=(crossings one mn left X.acc acc).2
  have y:=(crossings one mn cf X.acc acc).1
  have k:=CalendarPitch.cutoffBound X one low cap
  nlinarith only [x,k,mul_le_mul_of_nonneg_left y (Real.exp_pos (CalendarPitch.comparison z C)).le]

lemma smallerStep {p:Params} {m z C P θ:ℝ} (X:Window m C p.ε z) (virt:m≤(p.n:ℝ)) (one:1≤m)
    (acc:(p.n:ℝ)^2*p.ε≤1) (src:C≤P) (top:P≤2*z^4) (ex:P=(p.R/p.γ)^2)
    (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) (non:Nonempty (Instance p))
    {η:ℝ} (step:0<η) {T:ℕ}
    (temp:θ=scale m C p.ε*z^4868) (chosen:η*p.R^2≤θ)
    (fund:(T:ℝ)*(θ*p.ε)*2^143≤C):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  have z1:1≤z:=by linarith only [X.large]
  have c128:128≤C:=by linarith only [X.floor,X.large]
  have p128:128≤P:=c128.trans src
  have cp:0<C:=by linarith only [c128]
  have pp:=cp.trans_le src
  have n1:=one.trans virt
  have size:z≤m-1:=X.log ▸ Real.log_le_sub_one_of_pos X.pop
  have n4:4≤(p.n:ℝ):=by linarith only [size,virt,X.large]
  have small:(p.n:ℝ)*p.ε≤1:=by
    have h: (p.n:ℝ)≤(p.n:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_left n1 (zero_le_one.trans n1)]
    exact (mul_le_mul_of_nonneg_right h X.acc.le).trans acc
  have t0:1024≤θ:=temp ▸ (resources X).2.2.2.2.2
  have tp:0<θ:=by linarith only [t0]
  by_cases cool:θ*p.ε*(p.n:ℝ)≤1
  · have h:=CrossoverSize.low one (by linarith only [c128]:1≤C) X.acc
    have hp:=X.pop.trans_le (Balance.crossing one (by linarith only [c128]:1≤C) X.acc).1
    have norm:=population X.acc hp acc h
    have share:512*P≤z^4868:=by
      nlinarith only [top,mul_le_mul_of_nonneg_right X.large (pow_nonneg (zero_le_one.trans z1) 4),
        pow_le_pow_right₀ z1 (by decide:5≤4868),pow_nonneg (zero_le_one.trans z1) 4]
    have nc:(p.n:ℝ)*P≤θ:=by
      rw [temp];nlinarith only [mul_le_mul_of_nonneg_right norm pp.le,mul_le_mul_of_nonneg_left share hp.le]
    have cost:(T:ℝ)*(θ*p.ε)*4096≤P:=by nlinarith only [fund,src,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (mul_pos tp X.acc).le]
    have easy:(T:ℝ)*(θ*p.ε)≤P:=by nlinarith only [cost,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (mul_pos tp X.acc).le]
    have pz:P≤z^5:=by nlinarith only [top,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg (zero_le_one.trans z1) 4)]
    have lg:Real.log P≤z/100:=by
      simpa only [Real.log_exp] using Real.log_le_log pp (pz.trans (CentralUnits.le_monomial z1 (CentralUnits.explicit_threshold X.large) (by decide)))
    have work:=(CalendarSmall.logarithm X.log (by linarith only [X.large]) X.pop X.acc (by linarith only [p128])
      (by linarith only [t0]) lg (he.le.trans (by linarith only [Real.log_two_lt_d9])) X.right easy).resolve_right p128.not_gt
    have two:2≤(p.n:ℕ):=by exact_mod_cast (show (2:ℝ)≤p.n by linarith only [n4])
    exact CalendarSmall.fromCosts p128 ex step rp yp X.acc he two nc cool t0 chosen cost
      (work.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right virt _) pp.le))
  · obtain ⟨I⟩:=non
    apply RowCapacity.sample I X.acc he rp yp step n4 (ex ▸ (by linarith only [p128]:4≤P)) small
    rw [←ex,le_div_iff₀ (by norm_num)]
    have spent:=mul_le_mul_of_nonneg_right (le_of_not_ge cool) (show 0≤(T:ℝ)*2^143 by positivity)
    nlinarith only [spent,mul_le_mul_of_nonneg_right (fund.trans src) (zero_le_one.trans n1)]

lemma realized {p:Params} {m z C P:ℝ} (X:Window m C p.ε z)
    (one:1≤m) (virt:m≤(p.n:ℝ)) (acc:(p.n:ℝ)^2*p.ε≤1)
    (src:C≤P) (top:P≤2*z^4) (ex:P=(p.R/p.γ)^2) {d:ℕ}
    (run:let h:=scale m C p.ε
         let V:=(z^8)^3*(root h z)^2
         ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (131072*h) C≤(2:ℝ)^(3*d+24)*z^4868*B.trace.length)
    (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) (non:Nonempty (Instance p)) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊C/((2:ℝ)^(3*d+169)*z^4868*scale (p.n:ℝ) C p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let h:=scale m C p.ε
  let θ:=h*z^4868
  let L:ℝ:=2^(3*d+24)
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have n1:=one.trans virt
  have c1:1≤C:=by linarith only [X.floor,X.large]
  have cp:=zero_lt_one.trans_le c1
  obtain ⟨mh,_,_⟩:=Balance.crossing one c1 X.acc
  have hp:0<h:=X.pop.trans_le mh
  have nh:=(Balance.crossing n1 c1 X.acc).1
  have physical:=(crossings one virt c1 X.acc acc).1
  have cost:(T:ℝ)*(θ*p.ε)*L*2^144≤C:=by
    have pn:0<scale (p.n:ℝ) C p.ε:=(zero_lt_one.trans_le n1).trans_le nh
    have ep:=X.acc
    have den:0<(2:ℝ)^(3*d+169)*z^4868*scale (p.n:ℝ) C p.ε*p.ε:=by positivity
    have f:=((Nat.cast_le (α:=ℝ)).mpr fund).trans (Nat.floor_le (div_nonneg cp.le den.le))
    have endp:=(le_div_iff₀ den).mp f
    rw [show 3*d+169=(3*d+24)+145 by omega,pow_add] at endp
    change h≤2*scale (p.n:ℝ) C p.ε at physical
    have w:=mul_le_mul_of_nonneg_right physical (show 0≤(T:ℝ)*z^4868*p.ε*L*2^144 by dsimp only [L];positivity)
    dsimp only [L,θ] at *
    nlinarith only [w,endp]
  have tp:0<θ:=mul_pos hp (pow_pos zp _)
  have Ln:1≤L:=one_le_pow₀ (by norm_num)
  have tn:0≤(T:ℝ)*(θ*p.ε):=mul_nonneg (Nat.cast_nonneg _) (mul_pos tp X.acc).le
  by_cases little:η*p.R^2≤θ
  · apply smallerStep X virt one acc src top ex he rp yp non step rfl little
    nlinarith only [cost,mul_le_mul_of_nonneg_right Ln tn,tn]
  apply CalendarResult.largeStep X one virt top ex run he rp yp (le_of_lt (lt_of_not_ge little))
  change (T:ℝ)*(θ*p.ε)*L≤C
  nlinarith only [cost,mul_nonneg tn (zero_le_one.trans Ln)]

lemma window {p:Params} {z C v η:ℝ} {T:ℕ} (lz:z=Real.log (p.n:ℝ))
    (vz:v=min z (-Real.log p.ε/3)) (big:10000000000≤v)
    (floor:8589934592*v≤C) (top:C≤2*v^4)
    (left:2*z≤ -Real.log p.ε) (right:-Real.log p.ε≤6*z)
    (ex:C=(p.R/p.γ)^2) (ep:0<p.ε) (he:p.ε<Real.log 2)
    (rp:0<p.R) (yp:0<p.γ) (non:Nonempty (Instance p)) (step:0<η):
    ∃m:ℝ,Window m C p.ε v ∧ CalendarPitch.Realizes p m v C η T
      (if 3*z≤ -Real.log p.ε then 24 else 169):=by
  have vp:0<v:=by linarith only [big]
  have cf:2147483648*v≤C:=by linarith only [floor,vp.le]
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  by_cases exactPop:3*z≤ -Real.log p.ε
  · have eq:v=z:=vz.trans (min_eq_left (by linarith only [exactPop]))
    clear vz;subst v
    refine ⟨(p.n:ℝ),⟨big,lz,np,ep,exactPop,right,cf,top⟩,?_⟩
    rw [ite_eq_left exactPop]
    intro u d X source bank cost
    exact CalendarResult.realized X source top ex bank he rp yp step cost
  · have eq:v= -Real.log p.ε/3:=vz.trans (min_eq_right (by linarith only [lt_of_not_ge exactPop]))
    have vn:v≤z:=vz ▸ min_le_left ..
    have pop:Real.exp v≤(p.n:ℝ):=by simpa only [lz,Real.exp_log np] using Real.exp_le_exp.mpr vn
    have physical:(p.n:ℝ)^2*p.ε≤1:=by
      rw [←Real.exp_log np,←Real.exp_nat_mul,←Real.exp_log ep,←Real.exp_add,Real.exp_le_one_iff]
      simpa only [Real.log_exp,Nat.cast_ofNat,←lz] using (show 2*Real.log (p.n:ℝ)+Real.log p.ε≤0 by linarith only [left,lz])
    rw [ite_eq_right exactPop]
    refine ⟨Real.exp v,⟨big,(Real.log_exp _).symm,Real.exp_pos _,ep,by linarith only [eq],
      by linarith only [vp,eq],cf,top⟩,?_⟩
    intro u d X source bank cost
    exact realized X (Real.one_le_exp vp.le) pop physical source top ex bank he rp yp non step cost

end
end LongTails.Proofs.SeparableLogisticIsotonic.VirtualPopulation
