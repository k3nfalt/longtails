import LongTails.Proofs.SeparableLogisticRepeatedRank.Capacity
import LongTails.Proofs.SeparableLogisticRepeatedRank.Precision
import LongTails.Proofs.SeparableLogisticRepeatedRank.FiniteUpper

open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticRepeatedRank

lemma paid (p:Params){r:ℕ}{v:ℝ}(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(n5:5≤(p.n:ℕ))(prec:(p.n:ℝ)^2*p.ε<1)
    (r2:2≤r)(rn:r<(p.n:ℕ))(v1:1≤v):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:ℕ:=(p.n:ℕ)-r
    let S:=log (1/(n*p.ε))/12
    let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
    (r:ℝ)≤v*(k:ℝ) → 16*v^2≤c → (r:ℝ)+8*v^2+1≤c →
    (c≤S ∨ n≤S) → log n<S →
    (⌊L/(4*(r:ℝ)*log c)⌋₊-1)^(r-1)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n c k S L ratio margin reserve depth high
  have v2:=one_le_pow₀ v1 (n:=2)
  have cm:16≤c:=by linarith only [margin,v2]
  have rc:(r:ℝ)+4≤c:=by linarith only [reserve,v2]
  have rr:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have kk:0<(k:ℝ):=by dsimp only [k];exact_mod_cast (Nat.sub_pos_of_lt rn)
  have fit:=feasibleGeometry v1 rr kk ratio margin reserve
  have tri:=attainedOfGeometry p rp gp ep r2 cm rc fit
  have both:=LongTails.Proofs.SeparableLogisticDimer.Pair.ranksPaid p r2 rn n5 rp gp ep (by linarith only [cm]:16/5≤c) prec (Or.inr depth) high
  exact tri.trans ((le_max_left ..).trans both)

lemma uniformFloor (p:Params)(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let u:=min n c
    let r:=rank u
    let S:=log (1/(n*p.ε))/12
    let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
    1000≤u → u≤S → log n<S →
    (⌊L/(4*(r:ℝ)*log c)⌋₊-1)^(r-1)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n c u r S L large depth high
  obtain ⟨r2,rn,_,_,v1,ratio,margin,reserve⟩:=calibrate (p.n:ℕ) (c:=c) large
  have nr:5≤n:=by linarith only [large,(min_le_left n c: u≤n)]
  have n5:5≤(p.n:ℕ):=by dsimp only [n] at nr;exact_mod_cast nr
  have h:c≤S ∨ n≤S:=(min_le_iff.mp depth).symm
  exact paid p ep rp gp n5 prec r2 rn v1 ratio margin reserve h high

lemma sampleFloor (p:Params){v:ℝ}(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1)(v1:1≤v):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let r:=⌊c-8*v^2-2⌋₊
    let S:=log (1/(n*p.ε))/12
    let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
    16*v^2+16≤c → c+c/v≤n → c≤S → log n<S →
    (⌊L/(4*(r:ℝ)*log c)⌋₊-1)^(r-1)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n c r S L large excess depth high
  obtain ⟨r2,rn,_,_,ratio,margin,reserve⟩:=proportional (p.n:ℕ) v1 large excess
  have cp:0<c:=by linarith only [large,sq_nonneg v]
  have nr:5≤n:=by linarith only [excess,div_nonneg cp.le (zero_le_one.trans v1),large,sq_nonneg v]
  have n5:5≤(p.n:ℕ):=by dsimp only [n] at nr;exact_mod_cast nr
  exact paid p ep rp gp n5 prec r2 rn v1 ratio margin reserve (Or.inl depth) high

lemma uniformPowers (p:Params)(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let u:=min n c
    let S:=log (1/(n*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    1000≤u → 1024*u*log c≤S → log n<S →
    (S/(128*u*log c))^(u-2*(u^(1/3:ℝ))^2-4)≤D ∧
    U≤2^40*(n*c+c*(1024*c*S)^u):=by
  intro n c u S D U large deep high
  let r:=rank u
  let d:=r-1
  let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
  let y:=S/(128*u*log c)
  have un:u≤n:=min_le_left ..
  have uc:u≤c:=min_le_right ..
  have up:0<u:=by linarith only [large]
  have np:=up.trans_le un
  have cp:=up.trans_le uc
  have lc:1≤log c:=by apply (le_log_iff_exp_le cp).mpr;linarith only [large,uc,exp_one_lt_d9]
  have lp:=zero_lt_one.trans_le lc
  have lu:u≤u*log c:=le_mul_of_one_le_right up.le lc
  have lu':log c≤u*log c:=le_mul_of_one_le_left lp.le (by linarith only [large])
  have us:u≤S:=by nlinarith only [lu,deep,up]
  have ss:64≤S:=by linarith only [us,large]
  have sp:=up.trans_le us
  have lcs:log c≤S:=by nlinarith only [lu',deep,lp]
  have nr:5≤n:=by linarith only [large,un]
  have n5:5≤(p.n:ℕ):=by dsimp only [n] at nr;exact_mod_cast nr
  have cal:=calibrate (p.n:ℕ) (c:=c) large
  obtain ⟨r2,rn,back,rc,_,_,_,_⟩:=cal
  change 2≤r at r2
  change r<(p.n:ℕ) at rn
  change (r:ℝ)+4≤c at rc
  change u-2*(u^(1/3:ℝ))^2-3≤(r:ℝ) at back
  have rr:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have ru:(r:ℝ)≤u:=by
    apply le_min _ (by linarith only [rc])
    dsimp only [n];exact_mod_cast rn.le
  have dr:(d:ℝ)=(r:ℝ)-1:=by dsimp only [d];rw [Nat.cast_sub (by omega)];norm_num
  have cost:L=(12*S-log 2)/100-(10*log 2+2*log c):=precisionLog np cp ep
  have ps:S/16≤L:=by nlinarith only [cost,deep,lu',lc,log_two_lt_d9]
  have y2:2≤y:=by dsimp only [y];apply (le_div_iff₀ (by positivity)).mpr;nlinarith only [deep,lu,up]
  have den:4*(r:ℝ)*log c≤4*u*log c:=mul_le_mul_of_nonneg_right (by linarith only [ru]) lp.le
  have four:2*y≤L/(4*(r:ℝ)*log c):=by
    dsimp only [y]
    rw [show 2*(S/(128*u*log c))=(S/16)/(4*u*log c) by ring]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) den).trans (div_le_div_of_nonneg_right ps (by positivity))
  let m:=⌊L/(4*(r:ℝ)*log c)⌋₊-1
  have low:=uniformFloor p ep rp gp prec large us high
  change m^d≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) at low
  have lower:(m:ℝ)^d≤D:=by dsimp only [D];exact_mod_cast low
  have ym:y≤(m:ℝ):=by
    have f:=Nat.lt_floor_add_one (L/(4*(r:ℝ)*log c))
    have fn:⌊L/(4*(r:ℝ)*log c)⌋₊≤m+1:=by dsimp only [m];omega
    have fr:(⌊L/(4*(r:ℝ)*log c)⌋₊:ℝ)≤(m:ℝ)+1:=by exact_mod_cast fn
    linarith only [f,fr,y2,four]
  constructor
  · have a:=rpow_le_rpow_of_exponent_le (by linarith only [y2]:1≤y) (by linarith only [back,dr]:u-2*(u^(1/3:ℝ))^2-4≤(d:ℝ))
    rw [rpow_natCast] at a
    exact a.trans ((pow_le_pow_left₀ (by linarith only [y2]) ym d).trans lower)
  · let X:=1024*c*S
    have c1:1≤c:=by linarith only [large,uc]
    have X1:1≤X:=by
      have h:=one_le_mul_of_one_le_of_one_le c1 (by linarith only [ss]:1≤S)
      dsimp only [X];nlinarith only [h]
    rcases le_total n c with nc|cn
    · have upper:=LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper.finitePrice p n5 ep nc ss lcs
      have ur:u=n:=min_eq_left nc
      have dne:(↑((p.n:ℕ)-2):ℝ)≤u:=by rw [ur];dsimp only [n];exact_mod_cast (Nat.sub_le (p.n:ℕ) 2)
      have t:=rpow_le_rpow_of_exponent_le X1 dne
      rw [rpow_natCast] at t
      change U≤2^40*c*X^((p.n:ℕ)-2) at upper
      have pos:=mul_nonneg np.le cp.le
      nlinarith only [upper,mul_le_mul_of_nonneg_left t cp.le,pos]
    · have ur:u=c:=min_eq_right cn
      have upper:=sampleUpper p ep prec (by linarith only [uc,large]:64≤c) cn (by rw [←ur];exact us : c≤S)
      have sm:1024*S/c≤X:=by
        have z:=div_le_self (show 0≤1024*S by positivity) c1
        dsimp only [X]
        nlinarith only [z,le_mul_of_one_le_left sp.le c1]
      have pw:=rpow_le_rpow (show 0≤1024*S/c by positivity) sm cp.le
      have p2:=le_mul_of_one_le_left (rpow_nonneg (zero_le_one.trans X1) u) c1
      change U≤2^40*(n*c+(1024*S/c)^c) at upper
      change U≤2^40*(n*c+c*X^u)
      rw [ur] at p2 ⊢
      nlinarith only [upper,pw,p2]

end LongTails.Proofs.SeparableLogisticRepeatedRank
