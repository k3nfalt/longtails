import LongTails.Proofs.SeparableLogisticSeededStart.Temperature
import LongTails.Proofs.SeparableLogisticRepeatedDepth

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFiniteWitness
namespace LongTails.Proofs.SeparableLogisticSeededStart

lemma depth {p:Params} {h r:ℕ} (hp:0 < h)(rr:2 ≤ r)
    (N:(p.n:ℕ)=r+3*h)(rp:0 < p.R)(gp:0 < p.γ) {c Q:ℝ}(price:(p.R/p.γ)^2=c)
    (qp:1024 ≤ Q)(nq:1024*(p.n:ℝ) ≤ Q)(sq:64*c ≤ Q)
    (ep:0 < p.ε)(eu:p.ε < Real.log 2)(risk:(p.n:ℝ)*p.ε*Q^12 ≤ 1)
    (m:ℕ)(mp:0 < m)(B:ℝ)(bp:0 < B):
    let a:=1/(100*(r:ℝ)*((r:ℝ)-1))
    let s:=1-1/(100*(r:ℝ))
    let σ:=c-(r:ℝ)/s
    256 ≤ σ → 1024*(r:ℝ) ≤ (h:ℝ)*σ → 4 ≤ a*Q →
    (m:ℝ)+1 ≤ min ((Q/256)^(1/((r-1:ℕ):ℝ))/2)
      (Real.log (Q/256)/(2*((r-1:ℕ):ℝ)*Real.log (1/a))) →
    ∃I:Instance p,∀j ≤ m^(r-1),p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  intro a s σ sp room aff step
  have rr' : (2:ℝ) ≤ r := by exact_mod_cast rr
  have r0 : 0 < (r:ℝ) := by linarith
  have rm : 0 < (r:ℝ)-1 := by linarith only [rr']
  have ap : 0 < a := by dsimp [a];apply one_div_pos.mpr;positivity
  have au : a < 1 := by dsimp [a];rw [div_lt_one (by positivity)];nlinarith only [rr',mul_le_mul_of_nonneg_left rr' (show 0 ≤ (r:ℝ)-1 by linarith)]
  have sl:9/10 ≤ s:=by
    have q:1/(100*(r:ℝ)) ≤ 1/10:=(div_le_iff₀ (by positivity)).mpr (by linarith only [rr'])
    dsimp only [s];linarith only [q]
  have su:s ≤ 1:=by dsimp only [s];exact sub_le_self _ (by positivity)
  have sq':64*σ ≤ Q:=by dsimp only [σ];linarith only [sq,show 0 ≤ (r:ℝ)/s by apply div_nonneg (Nat.cast_nonneg _) (by linarith only [sl])]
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
    let w : Fin r→ℝ := fun j=>if j=i then 1/131072 else 0
    have wn (j) : 0 ≤ w j := by dsimp [w];split  <;> norm_num
    have sum : (∑j,w j) ≤ 1/131072 := by simp [w]
    let cal:=schedule m i tail
    have ready : above a (2*(1/Q^2)) cal w := by
      apply above_mono a _ _ _ (schedule_above ap.le au.le m mp i tail nd w wn)
      simp only [w,ite_true]
      rw [←mul_div_assoc,mul_one,div_le_iff₀ (sq_pos_of_pos q0)]
      have pay:=mul_le_mul_of_nonneg_right rewards q0.le
      nlinarith only [pay,qp]
    have up : ((schedule m i tail).length:ℝ) ≤ (2*(m:ℝ))^tail.length := by exact_mod_cast schedule_upper m mp i tail
    obtain ⟨D,fail⟩:=allSteps hp rr N rp gp price ap au.le ss sl su rfl sp room qp aff nq sq' ep eu risk cal
      (by dsimp [cal];linarith only [time,up,qp]) w wn sum ready B bp
    exact ⟨D,fun j tj=>fail j (tj.trans (schedule_length m i tail))⟩

end LongTails.Proofs.SeparableLogisticSeededStart

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open Real

namespace LongTails.Proofs.SeparableLogisticSeededStart

noncomputable def strip (n:ℕ) (c ε:ℝ) : ℕ :=
  let h:=⌈1024*(n:ℝ)/(c-n)⌉₊
  let r:=n-3*h
  let Q:=(1/((n:ℝ)*ε))^(1/12:ℝ)
  let m:=⌊log (Q/(1024*c))/(2*((r-1:ℕ):ℝ)*log (100*(r:ℝ)*((r:ℝ)-1)))⌋₊-1
  if (n:ℝ)+256 ≤ c ∧ 2 ≤ r then m^(r-1) else 0

lemma shown {n:ℕ} {c ε:ℝ} (np:0 < (n:ℝ))(cp:0 < c)(ep:0 < ε):
    let S:=log (1/((n:ℝ)*ε))/12
    let h:=⌈1024*(n:ℝ)/(c-n)⌉₊
    let r:=n-3*h
    let d:=r-1
    (if (n:ℝ)+256 ≤ c ∧ 2 ≤ r then
      (max 1 ⌊(S-log (1024*c))/(2*(d:ℝ)*log (100*(r:ℝ)*((r:ℝ)-1)))⌋₊-1)^d else 0)=strip n c ε:=by
  intro S h r d
  rw [show ∀ v:ℕ,max 1 v-1=v-1 from fun v=>by omega]
  dsimp only [strip]
  have pos:0 < 1/((n:ℝ)*ε):=by positivity
  rw [log_div (rpow_pos_of_pos pos _).ne' (by positivity),log_rpow pos]
  dsimp only [S,h,r,d]
  rw [show (1/12:ℝ)*log (1/((n:ℝ)*ε))=log (1/((n:ℝ)*ε))/12 by ring]

lemma stripHard {p:Params} (rp:0 < p.R)(gp:0 < p.γ)(ep:0 < p.ε)(eu:p.ε < log 2)
    (seed:Instance p)(η:ℝ)(eta:0 < η):
    ∃I:Instance p,∀j ≤ strip p.n ((p.R/p.γ)^2) p.ε,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let n:ℕ:=p.n
  let c:=(p.R/p.γ)^2
  let h:=⌈1024*(n:ℝ)/(c-n)⌉₊
  let r:=n-3*h
  let Q:=(1/((n:ℝ)*p.ε))^(1/12:ℝ)
  let d:=r-1
  let A:=100*(r:ℝ)*((r:ℝ)-1)
  let V:=Q/(1024*c)
  let z:=log V/(2*(d:ℝ)*log A)
  let m:=⌊z⌋₊-1
  change ∃I:Instance p,∀j ≤ (if (n:ℝ)+256 ≤ c ∧ 2 ≤ r then m^d else 0),p.ε < _
  by_cases guard:(n:ℝ)+256 ≤ c ∧ 2 ≤ r
  case neg => rw [ite_eq_right guard];exact ⟨seed,fun j hj=>by obtain rfl:=Nat.eq_zero_of_le_zero hj;simpa [loss_zero] using eu⟩
  rw [ite_eq_left guard]
  obtain ⟨gap,rr⟩:=guard
  have dp:0 < d := by dsimp [d];omega
  by_cases m0:m=0
  · rw [m0,zero_pow dp.ne']
    refine ⟨seed,fun j hj=>?_⟩
    obtain rfl:=Nat.eq_zero_of_le_zero hj
    simpa [loss_zero] using eu
  have mp:0 < m := Nat.pos_of_ne_zero m0
  have mz:(m:ℝ)+1 ≤ z := by
    have f:0 < ⌊z⌋₊ := by dsimp [m] at mp;omega
    have le:m+1 ≤ ⌊z⌋₊ := by dsimp [m];omega
    simpa using (Nat.cast_le.mpr le).trans (Nat.floor_le ((Nat.floor_pos.mp f).trans' (by norm_num : (0:ℝ) ≤ 1)))
  have rr' : (2:ℝ) ≤ r := by exact_mod_cast rr
  have dd:(1:ℝ) ≤ d := by exact_mod_cast dp
  have dz:0 < (d:ℝ) := by linarith
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (p.n.pos)

  have cp:0 < c:=by linarith only [gap,n0]
  have cn:0 < c-n:=by linarith only [gap]
  have hp:0 < h:=Nat.ceil_pos.mpr (div_pos (by positivity) cn)
  have N:n=r+3*h:=by dsimp [r] at rr ⊢;omega
  have nn:(n:ℝ)=(r:ℝ)+3*(h:ℝ):=by exact_mod_cast N
  have hh:(1024*(n:ℝ)) ≤ (h:ℝ)*(c-n):=(div_le_iff₀ cn).mp (Nat.le_ceil _)
  have dQ:0 < Q := rpow_pos_of_pos (one_div_pos.mpr (mul_pos n0 ep)) _
  have v0:0 < V:=by dsimp [V];positivity
  have A1:(100:ℝ) ≤ A := by dsimp [A];nlinarith only [rr',mul_le_mul_of_nonneg_left rr' (show 0 ≤ (r:ℝ)-1 by linarith)]
  have Ap : 0 < A := by linarith
  have la : 1 ≤ log A := (le_log_iff_exp_le Ap).mpr (by linarith only [exp_one_lt_d9,A1])
  have lp : 0 < log A := by linarith
  have mass:((m:ℝ)+1)*(2*(d:ℝ)*log A) ≤ log V := (le_div_iff₀ (by positivity)).mp mz
  have MP : 1 ≤ (m:ℝ) := by exact_mod_cast mp
  have det : 2*log A ≤ log V := by
    nlinarith only [mass,lp.le,mul_le_mul_of_nonneg_right dd lp.le,mul_le_mul_of_nonneg_right MP (mul_nonneg dz.le lp.le)]
  have pay : A^2 ≤ V := by
    apply (log_le_log_iff (sq_pos_of_pos Ap) (by positivity)).mp
    simpa only [log_pow,Nat.cast_ofNat] using det

  have va:V*(1024*c)=Q:=div_mul_cancel₀ _ (by positivity)
  have v1:1 ≤ V:=by nlinarith only [pay,A1,sq_nonneg (A-100)]
  have nq:1024*(n:ℝ) ≤ Q:=by nlinarith only [va,mul_le_mul_of_nonneg_right v1 cp.le,gap]
  have sq:64*c ≤ Q:=by nlinarith only [va,mul_le_mul_of_nonneg_right v1 cp.le,cp.le]
  have qp:1024 ≤ Q:=by nlinarith only [gap,sq,n0]
  have vq:V ≤ Q/256:=by nlinarith only [va,v0.le,mul_le_mul_of_nonneg_left (show 1 ≤ c by linarith only [gap,n0]) v0.le]
  have aff:4 ≤ 1/A*Q:=by rw [one_div_mul_eq_div,le_div_iff₀ Ap];nlinarith only [vq,pay,A1,mul_le_mul_of_nonneg_right A1 Ap.le]
  have risk:(n:ℝ)*p.ε*Q^12 ≤ 1 := by
    dsimp [Q];rw [←rpow_natCast,←rpow_mul (by positivity)]
    norm_num
    exact le_of_eq (by field_simp)
  have root: z ≤ (Q/256)^(1/(d:ℝ))/2 := by
    dsimp only [z]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [rpow_def_of_pos (by positivity)]
    have lg:=log_le_log v0 vq
    have lnq:0≤ log (Q/256) := by linarith only [det,lp,lg]
    have compare : log V/(2*(d:ℝ)*log A)*2 ≤ log (Q/256)*(1/(d:ℝ)) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left la lnq,lg]
    exact compare.trans (by linarith only [add_one_le_exp (log (Q/256)*(1/(d:ℝ)))])

  have slog:z ≤ log (Q/256)/(2*(d:ℝ)*log A):=div_le_div_of_nonneg_right (log_le_log v0 vq) (by positivity)
  let s:=1-1/(100*(r:ℝ))
  have den:0<100*(r:ℝ):=by positivity
  have sl:9/10 ≤ s:=by
    have q:1/(100*(r:ℝ)) ≤ 1/10:=(div_le_iff₀ den).mpr (by linarith only [rr'])
    dsimp only [s];linarith only [q]
  have rs:(r:ℝ)*(1-s)=1/100:=by dsimp only [s];field_simp;ring
  have paid:(r:ℝ)/s ≤ r+1:=(div_le_iff₀ (by linarith only [sl])).mpr (by nlinarith only [rs,sl])
  have h1:(1:ℝ) ≤ h:=by exact_mod_cast hp
  have sg:c-n ≤ c-(r:ℝ)/s:=by linarith only [paid,nn,h1]
  have sp:256 ≤ c-(r:ℝ)/s:=by linarith only [sg,gap]
  have room:1024*(r:ℝ) ≤ h*(c-(r:ℝ)/s):=by linarith only [nn,h1,hh,mul_le_mul_of_nonneg_left sg (Nat.cast_nonneg h)]
  let B:=η*p.R^2/(p.n:ℝ)
  have bb:0<B:=by dsimp [B];positivity
  have et: B*(p.n:ℝ)/p.R^2=η:=by dsimp [B];field_simp
  obtain ⟨I,hit⟩:=depth hp rr N rp gp (c:=c) rfl qp nq sq ep eu risk m mp B bb sp room aff
    (by simpa only [one_div_one_div] using le_min (mz.trans root) (mz.trans slog))
  exact ⟨I,fun j hj=>by simpa only [et] using hit j hj⟩

end LongTails.Proofs.SeparableLogisticSeededStart
