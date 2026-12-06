import LongTails.Proofs.SeparableLogisticPairedClock.Index
open Real
namespace LongTails.Proofs.SeparableLogisticPairedClock
noncomputable section
lemma calibrated {c S:ℝ}{r:ℕ}(rank:2≤r)(geo:3*(r:ℝ)-1≤c)(big:64≤c)
    (ok:(r:ℝ)*log c+log 256≤(2*S)):
    let q:=1-(3*(r:ℝ)-2)/c
    let ρ:=-log q
    let Q:=exp (S)
    let K:=⌈log c/ρ⌉₊
    let b:=⌊((2*S)-(r:ℝ)*log c-log 256)/ρ⌋₊
    0<q ∧ q≤1 ∧ 0<K ∧ q^K≤1/c ∧ 1024≤Q ∧ c≤Q ∧
      4/Q^2≤q^b*(1/c)^(r-1)/(64*c):=by
  intro q ρ Q K b
  have rr:2≤(r:ℝ):=by exact_mod_cast rank
  have cp:0<c:=by linarith only [big]
  have qp:0<q:=by dsimp only [q];rw [sub_pos,div_lt_one cp];linarith only [geo]
  have ql:q<1:=by dsimp only [q];have e:0<(3*(r:ℝ)-2)/c:=div_pos (by linarith only [rr]) cp;linarith only [e]
  have pp:0<ρ:=neg_pos.mpr (log_neg qp ql)
  have lc:0<log c:=log_pos (by linarith only [big])
  have ksmall:log c/ρ≤(K:ℝ):=Nat.le_ceil _
  have kp:0<K:=Nat.ceil_pos.mpr (div_pos lc pp)
  have paidK:log c≤(K:ℝ)*ρ:=(div_le_iff₀ pp).mp ksmall
  have cash:0≤(2*S)-(r:ℝ)*log c-log 256:=by linarith only [ok]
  have paidB:(b:ℝ)*ρ≤(2*S)-(r:ℝ)*log c-log 256:=(le_div_iff₀ pp).mp (Nat.floor_le (div_nonneg cash pp.le))
  have logNat (n:ℕ):q^n=exp (-((n:ℝ)*ρ)):=by rw [show -((n:ℝ)*ρ)=(n:ℝ)*log q by dsimp only [ρ];ring,exp_nat_mul,exp_log qp]
  have weak:q^K≤1/c:=by rw [logNat,←exp_log cp,one_div,←exp_neg];exact exp_le_exp.mpr (neg_le_neg paidK)
  have ls:log 256=2*log 16:=by rw [show (256:ℝ)=16^2 by norm_num,log_pow];norm_num
  have qr:16*c≤Q:=by
    rw [←exp_log (show 0<16*c by positivity),log_mul (by norm_num) cp.ne']
    exact exp_le_exp.mpr (by nlinarith only [ok,mul_le_mul_of_nonneg_right rr lc.le,ls])
  have money:exp (-(2*S))*256*c^r≤q^b:=by
    have h1:(256:ℝ)=exp (log 256):=(exp_log (by norm_num)).symm
    have h2:c^r=exp ((r:ℝ)*log c):=by rw [exp_nat_mul,exp_log cp]
    rw [logNat,h1,h2,←exp_add,←exp_add]
    exact exp_le_exp.mpr (by linarith only [paidB])
  refine ⟨qp,ql.le,kp,weak,by linarith only [qr,big],by linarith only [qr,cp],?_⟩
  have powQ:(Q^2)⁻¹=exp (-(2*S)):=by dsimp only [Q];rw [←exp_nat_mul,exp_neg];norm_num
  have split:c^(r-1)*c=c^r:=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤r)]
  rw [one_div,inv_pow]
  have prod:4/Q^2*(64*c*c^(r-1))≤q^b:=by
    calc _= ((Q^2)⁻¹*256)*(c^(r-1)*c):=by rw [div_eq_mul_inv];ring
         _≤_:=by rw [powQ,split];exact money
  rw [le_div_iff₀ (show 0<64*c by positivity),←div_eq_mul_inv,le_div_iff₀ (pow_pos cp _)]
  convert prod using 1;ring
end
end LongTails.Proofs.SeparableLogisticPairedClock
