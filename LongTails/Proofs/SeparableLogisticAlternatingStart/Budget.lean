import LongTails.Proofs.SeparableLogisticAlternatingStart.Depth
import LongTails.Proofs.SeparableLogisticVariablePadding

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open Real

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

noncomputable def diagonal (n:ℕ) (ε:ℝ) : ℕ :=
  let r:=n-14*⌈sqrt (n:ℝ)/2⌉₊
  let Q:=(1/((n:ℝ)*ε))^(1/12:ℝ)
  let m:=⌊log (Q/256)/(2*((r-1:ℕ):ℝ)*log (100*(r:ℝ)*((r:ℝ)-1)))⌋₊-1
  m^(r-1)

lemma diagonalHard {p:Params} (large:10000 ≤ (p.n:ℕ)) (price:(p.R/p.γ)^2=(p.n:ℝ))
    (rp:0 < p.R) (gp:0 < p.γ) (ep:0 < p.ε) (eu:p.ε < log 2) (seed:Instance p)
    (η:ℝ) (eta:0 < η) :
    ∃I:Instance p,∀j ≤ diagonal p.n p.ε,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let n:ℕ:=p.n
  let l:=⌈sqrt (n:ℝ)/2⌉₊
  let r:=n-14*l
  let Q:=(1/((n:ℝ)*p.ε))^(1/12:ℝ)
  let d:=r-1
  let A:=100*(r:ℝ)*((r:ℝ)-1)
  let z:=log (Q/256)/(2*(d:ℝ)*log A)
  let m:=⌊z⌋₊-1
  change ∃I:Instance p,∀j ≤ m^d,p.ε < _
  obtain ⟨ll,rr,N,lr,close⟩:=split large
  change 4 ≤ l at ll
  change 2 ≤ r at rr
  change n=r+14*l at N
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
  have np:(10000:ℝ) ≤ n := by exact_mod_cast large
  have nn : (n:ℝ)=(r:ℝ)+14*(l:ℝ) := by exact_mod_cast N
  have dQ:0 < Q := rpow_pos_of_pos (one_div_pos.mpr (mul_pos n0 ep)) _
  have half : (n:ℝ) ≤ 2*(r:ℝ) := by
    have foot := Nat.ceil_lt_add_one (by positivity : 0 ≤ sqrt (n:ℝ)/2)
    change (l:ℝ) < _ at foot
    have sq:=sq_sqrt n0.le
    have bound : (100:ℝ) ≤ sqrt (n:ℝ) :=by nlinarith only [sq,sqrt_nonneg (n:ℝ),np]
    nlinarith only [sq,nn,foot,np,mul_nonneg (show 0 ≤ sqrt (n:ℝ)-100 by linarith) (sqrt_nonneg (n:ℝ))]
  have A1:(100:ℝ) ≤ A := by dsimp [A];nlinarith only [rr',mul_le_mul_of_nonneg_left rr' (show 0 ≤ (r:ℝ)-1 by linarith)]
  have Ap : 0 < A := by linarith
  have la : 1 ≤ log A := (le_log_iff_exp_le Ap).mpr (by linarith only [exp_one_lt_d9,A1])
  have lp : 0 < log A := by linarith
  have mass:((m:ℝ)+1)*(2*(d:ℝ)*log A) ≤ log (Q/256) := (le_div_iff₀ (by positivity)).mp mz
  have MP : 1 ≤ (m:ℝ) := by exact_mod_cast mp
  have det : 2*log A ≤ log (Q/256) := by
    nlinarith only [mass,lp.le,mul_le_mul_of_nonneg_right dd lp.le,mul_le_mul_of_nonneg_right MP (mul_nonneg dz.le lp.le)]
  have pay : A^2 ≤ Q/256 := by
    apply (log_le_log_iff (sq_pos_of_pos Ap) (by positivity)).mp
    simpa only [log_pow,Nat.cast_ofNat] using det
  have rq : (n:ℝ) ≤ A := by dsimp [A];nlinarith only [half,rr',mul_le_mul_of_nonneg_left (show 1 ≤ (r:ℝ)-1 by linarith) (show 0 ≤ (r:ℝ) by positivity)]
  have nq:(n:ℝ)*(4*l+1) ≤ Q := by
    have k:(4*(l:ℝ)+1) ≤ (n:ℝ) := by linarith only [nn,rr',Nat.cast_nonneg (α:=ℝ) l]
    nlinarith only [mul_le_mul_of_nonneg_left k n0.le,pow_le_pow_left₀ n0.le rq 2,pay,sq_nonneg A]
  have aff : 4 ≤ 1/A*Q := by rw [one_div_mul_eq_div,le_div_iff₀ Ap];nlinarith only [pay,A1,mul_le_mul_of_nonneg_right A1 Ap.le]
  have qp : 1024 ≤ Q := by nlinarith only [pay,A1,sq_nonneg (A-100)]
  have risk:(n:ℝ)*p.ε*Q^12 ≤ 1 := by
    dsimp [Q];rw [←rpow_natCast,←rpow_mul (by positivity)]
    norm_num
    exact le_of_eq (by field_simp)
  have root: z ≤ (Q/256)^(1/(d:ℝ))/2 := by
    dsimp only [z]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [rpow_def_of_pos (by positivity)]
    have lnq:0≤ log (Q/256) := by linarith only [det,lp]
    have compare : log (Q/256)/(2*(d:ℝ)*log A)*2 ≤ log (Q/256)*(1/(d:ℝ)) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left la lnq]
    exact compare.trans (by linarith only [add_one_le_exp (log (Q/256)*(1/(d:ℝ)))])
  let B:=η*p.R^2/(p.n:ℝ)
  have bb:0<B:=by dsimp [B];positivity
  have et: B*(p.n:ℝ)/p.R^2=η:=by dsimp [B];field_simp
  obtain ⟨I,hit⟩:=depth ll rr lr N (by omega:64 ≤ (p.n:ℕ)) rp gp price qp nq ep eu risk m mp B bb aff
    (by simpa only [one_div_one_div] using le_min (mz.trans root) mz)
  exact ⟨I,fun j hj=>by simpa only [et] using hit j hj⟩

end LongTails.Proofs.SeparableLogisticAlternatingStart

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma padded {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:2*p.ε<Real.log 2)
    (η:ℝ) (hp:0<η) (T:ℕ) :
    let b:=min (p.n:ℕ) ⌊(p.R/p.γ)^2⌋₊-1
    10000 ≤ b → T ≤ diagonal b (2*p.ε) →
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  intro b big lim
  let c:=(p.R/p.γ)^2
  have exactMin : b+1=min (p.n:ℕ) ⌊c⌋₊ := by dsimp [b,c] at *;omega
  have hn:b<(p.n:ℕ) := by have en:=min_le_left (p.n:ℕ) ⌊c⌋₊;omega
  have en : b+1≤⌊c⌋₊ := exactMin.trans_le (min_le_right _ _)
  have room : (b:ℝ)+1≤c := by simpa using (Nat.cast_le.mpr en).trans (Nat.floor_le (sq_nonneg (p.R/p.γ)))
  have b0:0<(b:ℝ) := by exact_mod_cast (by omega:0<b)
  let d:ℕ+:=⟨b,by omega⟩
  apply LongTails.Proofs.SeparableLogisticVariablePadding.realize d (show 2≤b by omega) hn rp gp ep (b:ℝ) (by exact_mod_cast (by omega:1≤b)) room η hp T
  intro q seed α lo _
  have qg:0<q.γ:=div_pos rp (Real.sqrt_pos.mpr b0)
  have pQ:(q.R/q.γ)^2=(q.n:ℝ):=by
    change (p.R/(p.R/Real.sqrt (b:ℝ)))^2=b
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ rp.ne',Real.sq_sqrt b0.le]
  obtain ⟨I,fail⟩:=diagonalHard (p:=q) big pQ rp qg (mul_pos (by norm_num) ep) eu seed α (by linarith)
  exact ⟨I,fail T lim⟩

lemma paddedRank {n:ℕ} {c:ℝ} (cn:0≤c) :
    let u:=min (n:ℝ) c
    let b:=min n ⌊c⌋₊-1
    let r:=b-14*⌈Real.sqrt (b:ℝ)/2⌉₊
    10000≤b → u-7*Real.sqrt u-17≤((r-1:ℕ):ℝ) := by
  intro u b r big
  have ex:b+1=min n ⌊c⌋₊ := by dsimp [b] at *;omega
  have bU:(b:ℝ)≤u := by
    refine le_min ?_ ?_
    · exact_mod_cast (show b≤n by have h:=min_le_left n ⌊c⌋₊;omega)
    · exact (Nat.cast_le.mpr (show b≤⌊c⌋₊ by have h:=min_le_right n ⌊c⌋₊;omega)).trans (Nat.floor_le cn)
  have ub:u≤(b:ℝ)+2 := by
    by_cases low:n≤⌊c⌋₊
    · rw [min_eq_left low] at ex
      have h:(b:ℝ)+1=n:=by exact_mod_cast ex
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (le_of_not_ge low)] at ex
      have h:(b:ℝ)+1=⌊c⌋₊:=by exact_mod_cast ex
      exact (min_le_right _ _).trans (by linarith only [Nat.lt_floor_add_one c,h])
  obtain ⟨_,rr,_,_,ok⟩:=split big
  change 2≤r at rr
  rw [Nat.cast_sub (by omega:1≤r),Nat.cast_one]
  change (r:ℝ)-1≥(b:ℝ)-7*Real.sqrt (b:ℝ)-15 at ok
  linarith only [ok,Real.sqrt_le_sqrt bU,ub]

end LongTails.Proofs.SeparableLogisticAlternatingStart

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma selected {p : Params} (seed : Instance p) (rp : 0 < p.R) (gp : 0 < p.γ)
    (ep : 0 < p.ε) (eu : p.ε < Real.log 2) (η : ℝ) (hp : 0 < η) {T : ℕ} :
    let b := min (p.n:ℕ) ⌊(p.R/p.γ)^2⌋₊-1
    T ≤ (if 10000≤b ∧ p.ε≤1/4 then
      let r := b-14*⌈Real.sqrt (b:ℝ)/2⌉₊
      let d := r-1
      (max 1 ⌊Real.log (1/(2^97*(b:ℝ)*p.ε))/(24*(d:ℝ)*Real.log (100*(r:ℝ)*((r:ℝ)-1)))⌋₊-1)^d
    else 0) → ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[T] 0) := by
  intro b tier
  split at tier
  · rename_i gate
    apply padded rp gp ep (by linarith only [gate.2,Real.log_two_gt_d9]) η hp T gate.1
    have bn : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
    have changeLog : Real.log (((1/((b:ℝ)*(2*p.ε)))^(1/12:ℝ))/256)=
        Real.log (1/(2^97*(b:ℝ)*p.ε))/12 := by
      rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow (by positivity)]
      have fact : (256:ℝ)=2^8 := by norm_num
      rw [fact,Real.log_pow]
      simp only [one_div,Real.log_inv]
      rw [Real.log_mul bn.ne' (mul_pos (by norm_num) ep).ne',
        Real.log_mul (by norm_num : (2:ℝ)≠0) ep.ne',
        Real.log_mul (mul_pos (by positivity : 0<(2:ℝ)^97) bn).ne' ep.ne',
        Real.log_mul (pow_ne_zero 97 (by norm_num : (2:ℝ)≠0)) bn.ne',Real.log_pow]
      push_cast
      ring
    dsimp only at tier
    rw [show ∀ m : ℕ, max 1 m-1=m-1 from fun m => by omega] at tier
    change T ≤ diagonal b (2*p.ε)
    unfold diagonal
    dsimp only
    rw [changeLog]
    rw [div_div,show ∀ x y : ℝ,12*(2*x*y)=24*x*y from fun x y => by ring]
    exact tier
  · obtain rfl := Nat.eq_zero_of_le_zero tier
    exact ⟨seed,by simpa only [Function.iterate_zero_apply,loss_zero] using eu⟩

end LongTails.Proofs.SeparableLogisticAlternatingStart
