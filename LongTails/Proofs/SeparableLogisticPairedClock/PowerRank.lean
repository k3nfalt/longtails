import LongTails.Proofs.SeparableLogisticPairedClock.PowerCount
import LongTails.Theorems.SeparableLogisticLossGDLowerBound

open LongTails.Setups.SeparableLogisticLossGD Real

namespace LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
noncomputable section

set_option maxRecDepth 8192 in
lemma included (p:Params){m:ℕ}(mp:0<m)(room:2*m<(p.n:ℕ)):
    pairBudget p m≤OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  have mem:m-1∈Finset.range ⌊(((p.n:ℕ)-1:ℕ):ℝ)/((2:ℕ):ℝ)⌋₊:=by
    rw [Nat.floor_div_natCast,Nat.floor_natCast,Finset.mem_range];omega
  have le:=Finset.le_sup (f:=fun j=>pairBudget p (j+1)) mem
  rw [Nat.sub_add_cancel mp] at le
  apply le.trans
  unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  exact le_max_left ..
lemma price (p:Params){m:ℕ}(mp:0<m)(space:4*m≤(p.n:ℕ)):
    let r:=2*m
    let c:=(p.R/p.γ)^2
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    64≤c → 10*(r:ℝ)≤c → 8*(r:ℝ)*(1+log c)≤S →
      min (⌊exp S⌋₊-4) ⌊(S*c/(16*(r:ℝ)^2))^m⌋₊ ≤
        OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro r c S big fit cash
  have nr:r≤(p.n:ℕ)-r:=by dsimp only [r];omega
  have dec:r+((p.n:ℕ)-r)=(p.n:ℕ):=by omega
  let N:=(p.n:ℕ)-r
  have na:0<(N:ℝ):=by exact_mod_cast (show 0<N by dsimp only [N,r];omega)
  have le:(r:ℝ)≤N:=by exact_mod_cast nr
  have nn:(r:ℝ)+(N:ℝ)=(p.n:ℝ):=by exact_mod_cast dec
  have base:((p.n:ℝ)+r)/(N:ℝ)≤3:=by rw [div_le_iff₀ na];linarith only [le,nn]
  have sq:=pow_le_pow_left₀ (show 0≤((p.n:ℝ)+r)/(N:ℝ) by positivity) base 2
  have geometry:1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c:=by linarith only [sq,big]
  have rank: max 64 (3*(r:ℝ)-1)≤c:=max_le big (by linarith only [fit,show 0≤(r:ℝ) by positivity])
  have lg:log 256≤8:=by rw [show (256:ℝ)=2^8 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];nlinarith only [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have rr:2≤(r:ℝ):=by exact_mod_cast (show 2≤r by dsimp [r];omega)
  have pos:0≤(r:ℝ)*log c:=mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith only [big]))
  have enough:0≤2*S-(r:ℝ)*log c-log 256:=by nlinarith only [lg,rr,pos,cash]
  apply le_trans _ (included p mp (by dsimp [r] at nr;omega))
  unfold pairBudget
  rw [ite_eq_left (show max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c ∧ 0≤2*S-(r:ℝ)*log c-log 256 from ⟨rank,geometry,enough⟩)]
  apply min_le_min le_rfl
  exact Nat.floor_le_floor (scales mp big fit cash)

lemma selectedRank {n:ℕ}{c S:ℝ}(n5:5≤n)(c64:64≤c)(condition:(n:ℝ)≤c)
    (money:1024*(1+log c)≤S):
    let v:=min (max 1 ((n:ℝ)/40)) (S/(16*(1+log c)))
    let m:=⌊v⌋₊
    let r:ℝ:=(2*m:ℕ)
    0<m ∧ 4*m≤n ∧ 10*r≤c ∧ 8*r*(1+log c)≤S ∧
      min S ((n:ℝ)*log (c*S))≤80*((m:ℝ)*log (c*S)):=by
  intro v m r
  let a:=1+log c
  have cp:0<c:=by linarith only [c64]
  have lg:0≤log c:=log_nonneg (by linarith only [c64])
  have a1:1≤a:=by dsimp only [a];linarith only [lg]
  have ap:0<a:=zero_lt_one.trans_le a1
  change 1024*a≤S at money
  have ss:1024≤S:=by linarith only [money,a1]
  have sp:0<S:=by linarith only [ss]
  have nr:5≤(n:ℝ):=by exact_mod_cast n5
  have v1:1≤v:=le_min (le_max_left ..) ((le_div_iff₀ (by positivity)).mpr (by linarith only [money,ap]))
  have vm:(m:ℝ)≤v:=Nat.floor_le (zero_le_one.trans v1)
  have mp:1≤m:=Nat.le_floor (by exact_mod_cast v1)
  have mr:1≤(m:ℝ):=by exact_mod_cast mp
  have fl:v<(m:ℝ)+1:=Nat.lt_floor_add_one v
  have close:v≤2*(m:ℝ):=by linarith only [fl,mr]
  have limit:(m:ℝ)≤max 1 ((n:ℝ)/40):=vm.trans (min_le_left ..)
  have nroom:(m:ℝ)≤(n:ℝ)/4:=limit.trans (max_le (by linarith only [nr]) (by linarith only [nr]))
  have cases:(m:ℝ)≤1 ∨ (m:ℝ)≤(n:ℝ)/40:=le_max_iff.mp limit
  have mroom:4*m≤n:=by exact_mod_cast (show 4*(m:ℝ)≤n by linarith only [nroom])
  have mprice: (m:ℝ)*(16*a)≤S:=(le_div_iff₀ (by positivity)).mp (vm.trans (min_le_right ..))
  have re:r=2*(m:ℝ):=by dsimp only [r];push_cast;rfl
  have rp:0<r:=by rw [re];linarith only [mr]
  have fit:10*r≤c:=by rw [re];rcases cases with h|h <;> linarith only [c64,condition,h]
  have cash:8*r*a≤S:=by rw [re];linarith only [mprice]
  have loga:1≤log S:=by
    apply le_trans _ (log_le_log (exp_pos 1) (show exp 1≤S from (le_of_lt Real.exp_one_lt_three).trans (by linarith only [ss])))
    rw [log_exp]
  let q:=log (c*S)
  have qa:a≤q:=by dsimp only [q,a];rw [log_mul cp.ne' sp.ne'];linarith only [loga]
  have qp:0<q:=ap.trans_le qa
  have coarse:min S ((n:ℝ)*q)≤80*((m:ℝ)*q):=by
    rcases le_total (max 1 ((n:ℝ)/40)) (S/(16*a)) with h|h
    · rw [show v=max 1 ((n:ℝ)/40) from min_eq_left h] at close
      have close:= (le_max_right 1 ((n:ℝ)/40)).trans close
      apply (min_le_right ..).trans
      nlinarith only [mul_le_mul_of_nonneg_right close qp.le,mul_nonneg (by positivity : 0≤(m:ℝ)) qp.le]
    · rw [show v=S/(16*a) from min_eq_right h,div_le_iff₀ (by positivity)] at close
      apply (min_le_left ..).trans
      nlinarith only [close,mul_le_mul_of_nonneg_left qa (Nat.cast_nonneg m),mul_nonneg (Nat.cast_nonneg m) qp.le]
  exact ⟨mp,mroom,fit,cash,coarse⟩

lemma gain {r c S k n:ℝ}(rp:0<r)(rn:r≤n)(fit:10*r≤c)(c64:64≤c)
    (cash:8*r*(1+log c)≤S)(kp:1≤k)
    (volume:(k+1)*log n≤k*log c ∨ (2*k+1)*log n≤k*log (c*S)):
    log (c*S)≤5*(2*k+1)*log (S*c/(16*r^2)):=by
  have cp:0<c:=by linarith only [c64]
  have lc:0≤log c:=log_nonneg (by linarith only [c64])
  have rs:8*r≤S:=by nlinarith only [cash,mul_nonneg rp.le lc]
  have sp:0<S:=by linarith only [rs,rp]
  have kn:0≤k:=by linarith only [kp]
  have lrn:=log_le_log rp rn
  have lrs:=log_le_log rp (show r≤S by linarith only [rs,rp])
  have dim:(2*k+1)*log r≤k*log (c*S):=by
    rcases volume with first|second
    · rw [log_mul cp.ne' sp.ne']
      nlinarith only [first,mul_le_mul_of_nonneg_left lrn (by linarith only [kp]:0≤k+1),mul_le_mul_of_nonneg_left lrs kn]
    · exact (mul_le_mul_of_nonneg_left lrn (by linarith only [kp])).trans second
  let X:=S*c/(16*r^2)
  have X2:2≤X:=by
    dsimp only [X];rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul rs fit (show 0≤10*r by positivity) sp.le,sq_nonneg r]
  have l2:=log_le_log (by norm_num:0<(2:ℝ)) X2
  have id:log X=log (c*S)-log 16-2*log r:=by
    dsimp only [X];rw [log_div (by positivity) (by positivity),mul_comm S c,
      log_mul (by norm_num:(16:ℝ)≠0) (pow_ne_zero _ rp.ne'),log_pow];push_cast;ring
  have l16:log 16≤4*log X:=by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];linarith only [l2]
  change log (c*S)≤5*(2*k+1)*log X
  nlinarith only [dim,mul_le_mul_of_nonneg_left l16 (by linarith only [kp]:0≤2*k+1),
    congrArg (fun v:ℝ=>(2*k+1)*v) id]
lemma paidRank {n:ℕ}{c S k:ℝ}(n5:5≤n)(c64:64≤c)(cn:(n:ℝ)≤c)
    (money:1024*(1+log c)≤S)(kp:1≤k)
    (volume:(k+1)*log (n:ℝ)≤k*log c ∨ (2*k+1)*log (n:ℝ)≤k*log (c*S)):
    ∃m:ℕ,0<m ∧ 4*m≤n ∧
    let r:ℝ:=(2*m:ℕ)
    10*r≤c ∧ 8*r*(1+log c)≤S ∧
      min S ((n:ℝ)*log (c*S))≤400*(2*k+1)*((m:ℝ)*log (S*c/(16*r^2))):=by
  let m:=⌊min (max 1 ((n:ℝ)/40)) (S/(16*(1+log c)))⌋₊
  let r:ℝ:=(2*m:ℕ)
  obtain ⟨mp,space,fit,cash,price⟩:=selectedRank n5 c64 cn money
  change 0<m at mp
  change 4*m≤n at space
  change 10*r≤c at fit
  change 8*r*(1+log c)≤S at cash
  have rp:0<r:=by dsimp only [r];positivity
  have rn:r≤(n:ℝ):=by dsimp only [r];exact_mod_cast (show 2*m≤n by omega)
  have val:=gain rp rn fit c64 cash kp volume
  refine ⟨m,mp,space,fit,cash,?_⟩
  apply price.trans
  change 80*((m:ℝ)*log (c*S))≤400*(2*k+1)*((m:ℝ)*log (S*c/(16*r^2)))
  nlinarith only [mul_le_mul_of_nonneg_left val (Nat.cast_nonneg m)]

lemma lowerProfile (p:Params){k:ℝ}(n5:5≤(p.n:ℕ))(kp:1≤k):
    let c:=(p.R/p.γ)^2
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    let D:=OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    64≤c → (p.n:ℝ)≤c → 1024*(1+log c)≤S →
    ((k+1)*log (p.n:ℝ)≤k*log c ∨ (2*k+1)*log (p.n:ℝ)≤k*log (c*S)) →
      min S ((p.n:ℝ)*log (c*S))≤400*(2*k+1)*log ((D:ℝ)+5):=by
  intro c S D c64 cn money volume
  obtain ⟨m,mp,space,fit,cash,claim⟩:=paidRank n5 c64 cn money kp volume
  let r:ℝ:=(2*m:ℕ)
  let X:=S*c/(16*r^2)
  have lg:0≤log c:=log_nonneg (by linarith only [c64])
  have sp:0<S:=by linarith only [money,lg]
  have xp:0<X:=by dsimp only [X,r];positivity
  have result:=price p mp space c64 fit cash
  change min (⌊exp S⌋₊-4) ⌊X^m⌋₊≤D at result
  have dp:0<(D:ℝ)+5:=by positivity
  rcases min_le_iff.mp result with first|last
  · have fl:=Nat.lt_floor_add_one (exp S)
    have bd:((⌊exp S⌋₊:ℕ):ℝ)≤(D:ℝ)+4:=by exact_mod_cast (show ⌊exp S⌋₊≤D+4 by omega)
    have sl:S≤log ((D:ℝ)+5):=(le_log_iff_exp_le dp).mpr (by linarith only [bd,fl])
    apply (min_le_left ..).trans (sl.trans _)
    apply le_mul_of_one_le_left (sp.le.trans sl)
    linarith only [kp]
  · have fl:=Nat.lt_floor_add_one (X^m)
    have bd:((⌊X^m⌋₊:ℕ):ℝ)≤(D:ℝ):=by exact_mod_cast last
    have cap: log (X^m)≤log ((D:ℝ)+5):=log_le_log (pow_pos xp _) (by linarith only [fl,bd])
    rw [log_pow] at cap
    apply claim.trans
    apply mul_le_mul_of_nonneg_left cap
    linarith only [kp]

end
end LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
