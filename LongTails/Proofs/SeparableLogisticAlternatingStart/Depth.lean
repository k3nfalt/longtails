import LongTails.Proofs.SeparableLogisticAlternatingStart.Execution
import LongTails.Proofs.SeparableLogisticAlternatingStart.Temperature
import LongTails.Proofs.SeparableLogisticRepeatedDepth
import LongTails.Proofs.SeparableLogisticSimplexWitness

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticSimplexWitness
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPairedClock.Steps
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

set_option maxHeartbeats 900000 in
lemma allSteps {p:Params} {l r:ℕ} (ll:4 ≤ l) (rr:2 ≤ r) (lr:(r:ℝ) ≤ 4*(l:ℝ)^2)
    (N:(p.n:ℕ)=r+14*l) (n64:64 ≤ (p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (price:(p.R/p.γ)^2=(p.n:ℝ))
    {s a Q:ℝ} (ha:0<a) (au:a ≤ 1) (ss:s=1-((r:ℝ)-1)*a) (lev:s=1-1/(100*(r:ℝ)))
    (qp:1024 ≤ Q) (aff:4 ≤ a*Q) (nq:(p.n:ℝ)*(4*l+1) ≤ Q)
    (ep:0<p.ε) (eu:p.ε<Real.log 2) (risk:(p.n:ℝ)*p.ε*Q^12 ≤ 1)
    (cal:List (Fin r)) (tq:(cal.length:ℝ)+4 ≤ Q) (u:Fin r→ℝ) (un:∀i,0 ≤ u i)
    (us:(∑i,u i) ≤ 1/128) (ready:above a (2*(1/Q^2)) cal u) (B:ℝ) (bp:0<B) :
    ∃I:Instance p,∀j ≤ cal.length,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let g:=p.γ/p.R
  have hg:0<g:=div_pos gp rp
  have scale:p.R*g=p.γ := by dsimp [g];field_simp
  have pn:(p.n:ℝ)*g^2=1 := by rw [←price];dsimp [g];field_simp
  have n64':64 ≤ (p.n:ℝ) := by exact_mod_cast n64
  apply allStepsOfHot (k:=(p.n:ℕ)-1) (by omega) (by omega) hg (by nlinarith only [pn,mul_le_mul_of_nonneg_right n64' (sq_nonneg g)]) rp scale ep eu qp (by linarith only [tq]) risk _ B bp
  intro B hot
  let k:ℝ:=14*l
  let δ:=1/Q^2
  let V:=(a/4)*δ/4
  let d:=Real.exp (-(B*V))
  have q0 : 0<Q := by linarith only [qp]
  have q1 : 1 ≤ Q := by linarith only [qp]
  have b1 : 1 ≤ B := (one_le_pow₀ q1).trans hot
  have b0:0<B := by linarith only [b1]
  have l0 : (4:ℝ) ≤ l := by exact_mod_cast ll
  have r0 : (2:ℝ) ≤ r := by exact_mod_cast rr
  have nn : (p.n:ℝ)=(r:ℝ)+14*(l:ℝ) := by exact_mod_cast N
  have lowN : (p.n:ℝ) ≤ Q := by nlinarith only [nq,l0,mul_nonneg (show 0 ≤ (p.n:ℝ) by positivity) (show 0 ≤ (l:ℝ) by positivity)]
  have lq : 56*(l:ℝ) ≤ Q := by nlinarith only [nq,mul_le_mul_of_nonneg_right n64' (show 0 ≤ 4*(l:ℝ)+1 by positivity),l0]
  have qsq : 1 ≤ Q^2 := one_le_pow₀ q1
  have qsq' : Q ≤ Q^2 := by nlinarith only [mul_le_mul_of_nonneg_right q1 q0.le]
  have dp : 0<δ := by dsimp [δ];positivity
  have d1 : δ ≤ 1 := (div_le_one (sq_pos_of_pos q0)).mpr qsq
  have dv : 2*V ≤ 1/Q^2 := by dsimp only [V];change 2*(a/4*δ/4) ≤ δ;nlinarith only [mul_le_mul_of_nonneg_right au dp.le,dp]
  have sl : 9/10  ≤  s := by rw [lev];have h:1/(100*(r:ℝ)) ≤ 1/10:=(div_le_iff₀ (by positivity)).mpr (by linarith);linarith
  have su : s ≤ 1 := by rw [lev];exact sub_le_self _ (by positivity)
  have hs : ((Fintype.card (Fin r):ℝ)-1)*a ≤ 1 := by simp only [Fintype.card_fin];linarith
  obtain ⟨temp,d0,cost,scl,err,start,es,eg⟩:=heat qp aff au hot cal.length r tq (by linarith only [lowN,nn,l0])
  obtain ⟨z,zn,zs,trace⟩:=positive_witness ha.le au hs b0 dp scl cal u un (by linarith only [us] : (∑i,u i) ≤ (1/64)/2) (by norm_num : (1/64:ℝ) ≤ 1/4) ready cost
  have zsum : (∑i,z i) ≤ 1/64 := by simpa only [abs_of_nonneg (zn _)] using zs
  obtain ⟨H⟩:=dataset ll rr lr N rp gp price ha.le ss lev z zn zsum
  have hη : 1/Q^2 ≤ 1/(28*(l:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith only [lq,qsq',l0])
  have dη : d ≤ 1/(28*(l:ℝ)) := d0.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith only [qsq',lq,qsq]))
  have η8 : 2*V ≤ 1/8 := dv.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [qp,qsq']))
  have sp : (4*l-1:ℕ) ≤ 4*l := Nat.sub_le _ _
  have st : ((4*l-1:ℕ):ℝ) ≤ 4*(l:ℝ) := by exact_mod_cast sp
  have bdose:=temp (((4*l-1:ℕ):ℝ)*(p.n:ℝ)) (1/(28*(l:ℝ))) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_right st (show 0 ≤ (p.n:ℝ) by positivity),nq,qsq',n64']) (dv.trans hη)
  have kb : k ≤ Q := by dsimp only [k];linarith only [lowN,nn,r0]
  have hdose:=temp k (1/8) (by dsimp [k];positivity) (kb.trans qsq') η8
  rw [show B*(1/8)=B/8 by ring] at hdose
  have large10 : (5:ℝ) ≤ Q^10 := (show (5:ℝ) ≤ 1024^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) qp 10)
  have acc : (p.n:ℝ)*p.ε<δ/4 := by
    rw [show (12:ℕ)=2+10 by rfl,pow_add] at risk
    have ne : 0<(p.n:ℝ)*p.ε := by positivity
    have z':=mul_le_mul_of_nonneg_left large10 (mul_nonneg ne.le (sq_nonneg Q))
    dsimp only [δ];field_simp;nlinarith only [risk,z',mul_pos ne (sq_pos_of_pos q0)]
  refine ⟨H.data,stoppedTrace ll lr rp ha.le au ss sl su b0.le trace zn H dη bdose err start ?_ ?_ ?_ (by linarith only [acc,d1]) ?_⟩
  · intro t ht
    have h:=es t
    simp only [Fintype.card_fin]
    change d+(1+(r:ℝ)*B)*err t+(r:ℝ)*Real.exp (-(B*a*δ/4))≤err (t+1) at h
    change 14*(l:ℝ)*Real.exp (-(B/8))≤d at hdose
    linarith only [hdose,h]
  · intro t ht
    have ce := (le_min_iff.mp cost).1
    change (cal.length:ℝ)*(2*Real.log (2/δ)/B)≤(1/64)/2 at ce
    have hp : 0 ≤ 2*Real.log (2/δ)/B := by
      have hh:=Real.log_nonneg ((le_div_iff₀ dp).mpr (by linarith only [d1]) : 1 ≤ 2/δ)
      positivity
    have sum : (∑i,|u i|) ≤ 1/128 := by simpa only [abs_of_nonneg (un _)] using us
    nlinarith only [sum,ce,(eg t ht).2,mul_nonneg (Nat.cast_nonneg t) hp]
  · calc
      _ = (cal.length:ℝ)*(k*Real.exp (-(B/8))) := by dsimp only [k];ring
      _  ≤  (cal.length:ℝ)*(1/(100*Q^2)) := mul_le_mul_of_nonneg_left (hdose.trans d0) (by positivity)
      _  ≤  1/100 := by rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)];nlinarith only [tq,qsq',sq_nonneg Q]
  · intro t ht
    linarith only [acc,(eg t ht.le).1,dp]
end LongTails.Proofs.SeparableLogisticAlternatingStart

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFiniteWitness
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma depth {p:Params} {l r:ℕ} (ll:4 ≤ l) (rr:2 ≤ r) (lr:(r:ℝ) ≤ 4*(l:ℝ)^2)
    (N:(p.n:ℕ)=r+14*l) (n64:64 ≤ (p.n:ℕ)) (rp:0 < p.R) (gp:0 < p.γ) (price:(p.R/p.γ)^2=(p.n:ℝ))
    {Q:ℝ} (qp:1024 ≤ Q) (nq:(p.n:ℝ)*(4*l+1) ≤ Q)
    (ep:0 < p.ε) (eu:p.ε < Real.log 2) (risk:(p.n:ℝ)*p.ε*Q^12 ≤ 1)
    (m:ℕ) (mp:0 < m) (B:ℝ) (bp:0 < B) :
    let a:=1/(100*(r:ℝ)*((r:ℝ)-1))
    4 ≤ a*Q →
    (m:ℝ)+1 ≤ min ((Q/256)^(1/((r-1:ℕ):ℝ))/2)
      (Real.log (Q/256)/(2*((r-1:ℕ):ℝ)*Real.log (1/a))) →
    ∃I:Instance p,∀j ≤ m^(r-1),p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  intro a aff step
  have rr' : (2:ℝ) ≤ r := by exact_mod_cast rr
  have r0 : 0 < (r:ℝ) := by linarith
  have rm : 0 < (r:ℝ)-1 := by linarith only [rr']
  have ap : 0 < a := by dsimp [a];apply one_div_pos.mpr;positivity
  have au : a < 1 := by dsimp [a];rw [div_lt_one (by positivity)];nlinarith only [rr',mul_le_mul_of_nonneg_left rr' (show 0 ≤ (r:ℝ)-1 by linarith)]
  let s:=1-1/(100*(r:ℝ))
  have ss : s=1-((r:ℝ)-1)*a := by dsimp [s,a];field_simp [rm.ne']
  have q0 : 0 < Q := by linarith
  obtain ⟨one,time,rewards⟩:=LongTails.Proofs.SeparableLogisticRepeatTuning.bounds (by omega : 0 < r-1) ap au (by positivity:0 < Q/256) step
  cases ids:List.finRange r with
  | nil => have hh:=congrArg List.length ids;simp at hh;omega
  | cons i tail =>
    have full : r=tail.length+1 := by simpa using congrArg List.length ids
    have nd : (i::tail).Nodup := ids ▸ List.nodup_finRange r
    have eq : r-1=tail.length := by omega
    rw [eq] at time rewards ⊢
    let w : Fin r→ℝ := fun j=>if j=i then 1/128 else 0
    have wn (j) : 0 ≤ w j := by dsimp [w];split  <;> norm_num
    have sum : (∑j,w j) ≤ 1/128 := by simp [w]
    let cal:=schedule m i tail
    have ready : above a (2*(1/Q^2)) cal w := by
      apply above_mono a _ _ _ (schedule_above ap.le au.le m mp i tail nd w wn)
      simp only [w,ite_true]
      rw [←mul_div_assoc,mul_one,div_le_iff₀ (sq_pos_of_pos q0)]
      have pay:=mul_le_mul_of_nonneg_right rewards q0.le
      nlinarith only [pay,qp]
    have up : ((schedule m i tail).length:ℝ) ≤ (2*(m:ℝ))^tail.length := by exact_mod_cast schedule_upper m mp i tail
    obtain ⟨D,fail⟩:=allSteps ll rr lr N n64 rp gp price ap au.le ss rfl qp aff nq ep eu risk cal
      (by dsimp [cal];linarith only [time,up,qp]) w wn sum ready B bp
    exact ⟨D,fun j tj=>fail j (tj.trans (schedule_length m i tail))⟩

lemma split {n:ℕ} (large:10000 ≤ n) :
    let l:=⌈Real.sqrt (n:ℝ)/2⌉₊
    let r:=n-14*l
    4 ≤ l ∧ 2 ≤ r ∧ n=r+14*l ∧ (r:ℝ) ≤ 4*(l:ℝ)^2 ∧
      (r:ℝ)-1 ≥ (n:ℝ)-7*Real.sqrt (n:ℝ)-15 := by
  intro l r
  have n0:0 ≤ (n:ℝ):=Nat.cast_nonneg _
  have np:(10000:ℝ) ≤ n:=by exact_mod_cast large
  have s2:=Real.sq_sqrt n0
  have sp:0 ≤ Real.sqrt (n:ℝ):=Real.sqrt_nonneg _
  have lo : Real.sqrt (n:ℝ)/2 ≤ l := Nat.le_ceil _
  have hi : (l:ℝ) < Real.sqrt (n:ℝ)/2+1 := Nat.ceil_lt_add_one (by positivity)
  have s100 : (100:ℝ) ≤ Real.sqrt (n:ℝ) := by nlinarith only [sp,s2,np]
  have fit : 14*(l:ℝ)+2 ≤ n := by nlinarith only [hi,sp,s2,s100,mul_nonneg (show 0 ≤ Real.sqrt (n:ℝ)-100 by linarith) sp]
  have fitN : 14*l+2 ≤ n := by exact_mod_cast fit
  have exactR : n=r+14*l := by dsimp [r];omega
  have realR : (n:ℝ)=(r:ℝ)+14*(l:ℝ) := by exact_mod_cast exactR
  have four : 4 ≤ l := by exact_mod_cast (show (4:ℝ) ≤ l by linarith)
  refine ⟨four,by dsimp [r];omega,exactR,?_,?_⟩
  · have sq:=pow_le_pow_left₀ (by positivity) lo 2
    nlinarith only [sq,s2,realR,Nat.cast_nonneg (α:=ℝ) l]
  · linarith only [realR,hi]

end LongTails.Proofs.SeparableLogisticAlternatingStart
