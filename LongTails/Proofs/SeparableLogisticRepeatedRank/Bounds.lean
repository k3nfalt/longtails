import LongTails.Proofs.SeparableLogisticDimer.SampleTransition
import LongTails.Proofs.SeparableLogisticRepeatedRank.Rank
import LongTails.Proofs.SeparableLogisticDimer.PairBudget
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real
open LongTails.Proofs.SeparableLogisticRepeatedBudget
open LongTails.Proofs.SeparableLogisticDimer.SampleTransition
namespace LongTails.Proofs.SeparableLogisticRepeatedRank

lemma sampleUpper (p:Params)(he:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    64≤c → c≤n → c≤S →
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^40*(n*c+(1024*S/c)^c):=by
  intro n c S cm cn deep
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=by linarith only [cm,cn]
  have nr:5≤n:=by linarith only [cm,cn]
  have ne:n*p.ε≤1:=by
    change n^2*p.ε<1 at prec
    nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr,sq_nonneg (n-1)]) he.le]
  have mx:n≤2*c/p.ε:=(le_div_iff₀ he).mpr (by linarith only [ne,cm])
  let Z:=131072*max n (2*c/p.ε)*c
  let R:=max 2 (1+log Z/c)
  have dz:log Z=18*log 2+2*log c+log n+12*S:=by
    dsimp only [Z,S]
    rw [max_eq_right mx,log_mul (by positivity) cp.ne',log_mul (by norm_num) (by positivity),log_div (by positivity) he.ne',log_mul (by norm_num) cp.ne',one_div,log_inv,log_mul np.ne' he.ne',show log 131072=17*log 2 by rw [show (131072:ℝ)=2^17 by norm_num,log_pow];norm_num];ring
  have ns:log n≤12*S:=by
    have nf:n≤1/(n*p.ε):=by
      apply (le_div_iff₀ (mul_pos np he)).mpr
      change n^2*p.ε<1 at prec
      nlinarith only [prec]
    have h:=log_le_log np nf
    dsimp only [S];linarith only [h]
  have z:log Z≤27*S:=by linarith only [dz,ns,deep,cm,log_two_lt_d9,log_le_sub_one_of_pos cp]
  have rs:R≤28*S/c:=by
    apply max_le ((le_div_iff₀ cp).mpr (by linarith only [deep,cm])) _
    rw [show 1+log Z/c=(c+log Z)/c by field_simp]
    apply div_le_div_of_nonneg_right _ cp.le
    linarith only [deep,z]
  have e3:exp 3≤30:=by
    rw [show exp 3=exp 1^3 by simp]
    nlinarith only [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3]
  have r0:0≤R:=(by norm_num:0≤(2:ℝ)).trans (le_max_left ..)
  have sc:0≤S/c:=div_nonneg (cp.le.trans deep) cp.le
  have pR:exp 3*R≤1024*S/c:=by
    have p:=mul_le_mul e3 rs r0 (by norm_num)
    rw [mul_div_assoc] at p ⊢
    nlinarith only [p,sc]
  have pw:=rpow_le_rpow (mul_nonneg (exp_pos _).le r0) pR cp.le
  have upper:=envelope (p:=p) he (by linarith only [cm])
  change _≤2^38*(1+n*c+(exp 3*R)^c) at upper
  have nc1:1≤n*c:=one_le_mul_of_one_le_of_one_le (by linarith only [nr]) (by linarith only [cm])
  have pos:=rpow_nonneg (show 0≤1024*S/c by rw [mul_div_assoc];positivity) c
  norm_num at upper ⊢
  nlinarith only [upper,pw,nc1,pos]

lemma commonUpper (p:Params)(he:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    64≤c → 3*c≤n → c≤S →
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^40*(n*c+(1024*S/c)^c):=by
  intro n c S cm cn depth
  exact sampleUpper p he prec cm (by linarith only [cm,cn]) depth

lemma bounds (p:Params)(he:0<p.ε)(hr:0<p.R)(hg:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
    64≤c → 3*c≤n → c≤S → log n<S →
    (⌊L/(4*c*log c)⌋₊-1)^(⌊c⌋₊-5) ≤ SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) ∧
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^40*(n*c+(1024*S/c)^c):=by
  intro n c S L cm cn deep ns
  let r:=⌊c⌋₊-4
  let k:=(p.n:ℕ)-r
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=by linarith only [cm,cn]
  have nr:5≤n:=by linarith only [cm,cn]
  have n5:5≤(p.n:ℕ):=by dsimp only [n] at nr;exact_mod_cast nr
  have f64:64≤⌊c⌋₊:=Nat.le_floor (by exact_mod_cast cm)
  have r2:2≤r:=by dsimp only [r];omega
  have dr:(r:ℝ)+4≤c:=by dsimp only [r];rw [Nat.cast_sub (by omega)];norm_num;linarith only [Nat.floor_le cp.le]
  have rr:3*(r:ℝ)≤n:=by linarith only [dr,cn]
  have ri:3*r≤(p.n:ℕ):=by dsimp only [n] at rr;exact_mod_cast rr
  have rn:r<(p.n:ℕ):=by omega
  have k2:2*r≤k:=by dsimp only [k];omega
  have lower:=attained p (k:=k) hr hg he r2 (by linarith only [cm]:16≤c) dr k2
  change (⌊L/(4*c*log c)⌋₊-1)^(r-1)≤term p r k at lower
  have paid:=LongTails.Proofs.SeparableLogisticDimer.Pair.accessibleRank p r2 rn n5 hr hg he (by linarith only [cm]) prec (Or.inr deep) ns
  have eq:r-1=⌊c⌋₊-5:=by dsimp only [r];omega
  rw [eq] at lower
  refine ⟨lower.trans paid,?_⟩
  exact commonUpper p he prec cm cn deep
end LongTails.Proofs.SeparableLogisticRepeatedRank
