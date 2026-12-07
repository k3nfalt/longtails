import LongTails.Proofs.SeparableLogisticSparseCycle.Comparison
import LongTails.Proofs.SeparableLogisticRepeatedRank.Comparison
open Real
namespace LongTails.Proofs.SeparableLogisticSparseCycle

lemma leftLoss {n:ℕ} {c:ℝ} (np:0<(n:ℝ)) (hi:c≤n) :
    let h:=helpers n c
    let r:=n-3*h
    let v:=(n:ℝ)/max (sqrt n) (n-c)
    c≤((r-1:ℕ):ℝ)+516+6144*v := by
  intro h r v
  let x:ℝ:=n-c
  let y:=sqrt ((c-n)^2+24576*n)
  let D:=(y-x)/2
  let w:=max (sqrt n) x
  have xp:0≤x:=sub_nonneg.mpr hi
  have sp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have sq:=sq_sqrt np.le
  have yy:y^2=x^2+24576*n:=by
    dsimp only [y,x];rw [sq_sqrt (by positivity)];ring
  have dy:0≤D:=by
    have xy:x≤y:=by
      apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) (sqrt_nonneg _)
      linarith only [yy,np]
    dsimp only [D];linarith only [xy]
  have eq:D*(D+x)=6144*n:=by dsimp only [D];nlinarith only [yy]
  have ds:D≤80*sqrt n:=by
    apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) (by positivity)
    nlinarith only [eq,mul_nonneg dy xp,sq,np.le]
  have wp:0<w:=lt_of_lt_of_le sp (le_max_left ..)
  have vw:v*w=n:=div_mul_cancel₀ _ wp.ne'
  have dv:D≤6144*v:=by
    by_cases b:sqrt n≤x
    · have e:w=x:=max_eq_right b
      apply (mul_le_mul_iff_left₀ wp).mp
      rw [e] at vw ⊢;nlinarith only [vw,eq,sq_nonneg D]
    · have e:w=sqrt n:=max_eq_left (le_of_not_ge b)
      have vS:v=sqrt n:=(mul_right_cancel₀ sp.ne') (by rw [e] at vw;nlinarith only [vw,sq])
      linarith only [ds,vS,sp]
  have expr:(sqrt ((c-n)^2+24576*n)-(c-n))/2=x+D:=by dsimp only [x,D,y];ring
  have base:512-(c-(n:ℝ))=512+x:=by dsimp only [x];ring
  have cap:0≤ max (512+x) (x+D)/3:=by positivity
  have rounded: (h:ℝ)< max (512+x) (x+D)/3+1:=by
    dsimp only [h,helpers];rw [expr,base];exact Nat.ceil_lt_add_one cap
  have mx:max (512+x) (x+D)≤512+x+D:=max_le (by linarith only [dy]) (by linarith)
  have H:3*(h:ℝ)<515+x+D:=by linarith only [rounded,mx]
  have e:n≤r-1+1+3*h:=by dsimp only [r];omega
  have ec:(n:ℝ)≤((r-1:ℕ):ℝ)+1+3*(h:ℝ):=by exact_mod_cast e
  dsimp only [x] at H
  linarith only [H,ec,dv]

open LongTails.Proofs.SeparableLogisticRepeatedRank
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (box)
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate

lemma leftBox {n:ℕ} {c ε:ℝ} (cm:64≤c)(cn:c≤n)(nc:(n:ℝ)≤2*c):
    let S:=log (1/((n:ℝ)*ε))/12
    let d:=n-3*helpers n c-1
    2^18*log c*c≤S →
      (S/(16*c*log c))^d≤1+(profile n c ε:ℝ) := by
  intro S d rich
  let r:=n-3*helpers n c
  let t:=⌊(S-log (1024*(max (n:ℝ) c)^2))/(4*(1+log (32*c/(c-r))))⌋₊
  have cp:0<c:=by linarith only [cm]
  have np:0<(n:ℝ):=cp.trans_le cn
  have lc:1≤log c:=(le_log_iff_exp_le cp).mpr (by linarith only [cm,exp_one_lt_d9])
  have lp:0<log c:=zero_lt_one.trans_le lc
  have S0:0<S:=by nlinarith only [rich,mul_le_mul_of_nonneg_right lc cp.le,cp]
  have F0:0≤(profile n c ε:ℝ):=Nat.cast_nonneg _
  by_cases rr:2≤r
  case neg =>
    have dz:d=0:=by change r-1=0;omega
    rw [dz,pow_zero];linarith only [F0]
  obtain ⟨_,fee,_⟩:=helperCost (n:=n) (c:=c) (by exact_mod_cast np) rr
  change 512≤c-(r:ℝ) at fee
  have gp:0<c-(r:ℝ):=by linarith only [fee]
  let F:=32*c/(c-r)
  have f1:1≤F:=(one_le_div gp).mpr (by linarith only [cp,Nat.cast_nonneg (α:=ℝ) r])
  have fu:F≤c:=(div_le_iff₀ gp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left fee cp.le,cp])
  have lf:0≤log F:=log_nonneg f1
  have lfu:log F≤log c:=log_le_log (zero_lt_one.trans_le f1) fu
  have pos:0<4*(1+log F):=by linarith only [lf]
  have M:max (n:ℝ) c=n:=max_eq_left cn
  have cost:log (1024*(max (n:ℝ) c)^2)≤10+4*c:=by
    rw [M,log_mul (by norm_num) (sq_pos_of_pos np).ne',log_pow,show (1024:ℝ)=2^10 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_le_sub_one_of_pos np,nc]
  have tu:S/(16*log c)≤(t:ℝ):=by
    have lt:=Nat.lt_floor_add_one ((S-log (1024*(max (n:ℝ) c)^2))/(4*(1+log F)))
    change _<(t:ℝ)+1 at lt
    have cross: S-log (1024*(max (n:ℝ) c)^2)<((t:ℝ)+1)*(4*(1+log F)):=(div_lt_iff₀ pos).mp lt
    apply (div_le_iff₀ (by positivity)).mpr
    have q:4*(1+log F)≤8*log c:=by linarith only [lfu,lc]
    have bc:=mul_le_mul_of_nonneg_left q (show 0≤(t:ℝ)+1 by positivity)
    have pc:=mul_le_mul_of_nonneg_right cm lp.le
    have pc':=mul_le_mul_of_nonneg_left lc cp.le
    nlinarith only [cross,bc,cost,pc,pc',rich,cm,lc]
  have td:d≤t:=by
    have p:d≤r:=by change r-1≤r;omega
    have dd:(d:ℝ)≤c:=(show (d:ℝ)≤r by exact_mod_cast p).trans (by linarith only [fee])
    have y:c≤S/(16*log c):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [rich,mul_pos cp lp])
    exact_mod_cast ((dd.trans y).trans tu)
  have tp:0<t:=by
    have h:0<d:=by change 0<r-1;omega
    omega
  have floorValue: profile n c ε=(t+d).choose d:=by
    dsimp only [profile]
    rw [ite_eq_left (show 2≤r ∧ 0<t from ⟨rr,tp⟩),min_eq_left td]
  let y:=S/(16*c*log c)
  have yp:0≤y:=by dsimp only [y];positivity
  have dc:(d:ℝ)≤c:=by
    have dd:d≤r:=by change r-1≤r;omega
    have de:(d:ℝ)≤r:=by exact_mod_cast dd
    linarith only [de,fee]
  have bill: y*c=S/(16*log c):=by dsimp only [y];field_simp
  have under:=((mul_le_mul_of_nonneg_left dc yp).trans bill.le).trans tu
  rw [floorValue]
  linarith only [box yp under]

lemma floorTrade (p:Params)(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/((n:ℝ)*p.ε))/12
    let d:=n-3*helpers n c-1
    64≤c → c≤n → (n:ℝ)≤2*c → 2^18*log c*c≤S →
    (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(profile n c p.ε:ℝ))≤
      2^42*(16384*log c)^c*S^(c-d) := by
  intro n c S d cm cn nc rich
  let r:=n-3*helpers n c
  let D:ℝ:=1+(profile n c p.ε:ℝ)
  let A:ℝ:=16384*log c
  let y:=S/(16*c*log c)
  have cp:0<c:=by linarith only [cm]
  have np:0<(n:ℝ):=cp.trans_le cn
  have lc:1≤log c:=(le_log_iff_exp_le cp).mpr (by linarith only [cm,exp_one_lt_d9])
  have lp:0<log c:=zero_lt_one.trans_le lc
  have cs:c≤S:=by nlinarith only [rich,mul_le_mul_of_nonneg_left lc cp.le,cp]
  have s1:1≤S:=by linarith only [cm,cs]
  have dn:1≤D:=by dsimp only [D];linarith only [Nat.cast_nonneg (α:=ℝ) (profile n c p.ε)]
  have fit:2≤c-(d:ℝ):=by
    by_cases rr:2≤r
    · obtain ⟨_,fee,_⟩:=helperCost (n:=n) (c:=c) (by exact_mod_cast np) rr
      change 512≤c-(r:ℝ) at fee
      have dd:d≤r:=by change r-1≤r;omega
      have de:(d:ℝ)≤r:=by exact_mod_cast dd
      linarith only [de,fee]
    · have e:d=0:=by change r-1=0;omega
      rw [e];push_cast;linarith only [cm]
  have f0:0≤c-(d:ℝ):=by linarith only [fit]
  have a1:1≤A:=by dsimp only [A];linarith only [lc]
  have K1:1≤A^c:=one_le_rpow a1 cp.le
  have y0:0<y:=div_pos (zero_lt_one.trans_le s1) (by positivity)
  have ys:y≤S:=div_le_self (zero_le_one.trans s1) (by nlinarith only [mul_le_mul_of_nonneg_right cm lp.le,lc])
  have yd:y^d≤D:=leftBox cm cn nc rich
  have fee:y^c≤D*S^(c-d):=by
    rw [show c=(d:ℝ)+(c-d) by ring] at ⊢
    rw [Real.rpow_add y0,rpow_natCast]
    simpa only [add_sub_cancel_left] using mul_le_mul yd (rpow_le_rpow y0.le ys f0) (rpow_nonneg y0.le _) (zero_le_one.trans dn)
  have eq:1024*S/c=A*y:=by dsimp only [A,y];field_simp;ring
  have cost:(1024*S/c)^c≤A^c*(D*S^(c-d)):=by
    rw [eq,mul_rpow (zero_le_one.trans a1) y0.le]
    exact mul_le_mul_of_nonneg_left fee (zero_le_one.trans K1)
  have upper:=sampleUpper p ep prec cm cn cs
  let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
  change U≤2^40*((n:ℝ)*c+(1024*S/c)^c) at upper
  let total:=A^c*(D*S^(c-d))
  have sq:S^2≤S^(c-(d:ℝ)):=by simpa only [rpow_ofNat] using rpow_le_rpow_of_exponent_le s1 fit
  have pos:0≤S^(c-(d:ℝ)):=rpow_nonneg (zero_le_one.trans s1) _
  have ds:S^(c-(d:ℝ))≤total:=by
    exact (le_mul_of_one_le_left pos dn).trans (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans dn) pos) K1)
  have inc:(n:ℝ)*c≤2*total:=by nlinarith only [mul_le_mul_of_nonneg_right nc cp.le,pow_le_pow_left₀ cp.le cs 2,sq,ds]
  have p1:1≤total:=(one_le_rpow s1 f0).trans ds
  have scaled:1+U≤2^42*total:=by change _≤total at cost;nlinarith only [upper,cost,inc,p1]
  change (1+U)/D≤2^42*A^c*S^(c-d)
  apply (div_le_iff₀ (zero_lt_one.trans_le dn)).mpr
  convert scaled using 1
  dsimp only [total]
  ring

end LongTails.Proofs.SeparableLogisticSparseCycle

open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticSparseCycle

lemma leftTrade (p:Params)(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/((n:ℝ)*p.ε))/12
    let d:=n-3*helpers n c-1
    64≤c → c≤n → (n:ℝ)≤2*c → 2^18*log c*c≤S →
    (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ))≤
      2^42*(16384*log c)^c*S^(c-d) := by
  intro n c S d cm cn nc rich
  apply le_trans _ (floorTrade p ep prec cm cn nc rich)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact add_le_add_right (Nat.cast_le.mpr (publicFloor p)) 1

lemma leftProportionalTrade (p:Params){w:ℝ}(wp:0<w)(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/((n:ℝ)*p.ε))/12
    64≤c → c+c/w≤n → (n:ℝ)≤2*c → 2^18*log c*c≤S →
    (16384*log c)^(c/w)≤S →
    (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ))≤
      2^42*S^(6660+6145*w) := by
  intro n c S cm split nc rich deep
  let d:=n-3*helpers n c-1
  have cp:0<c:=by linarith only [cm]
  have gap:0<(n:ℝ)-c:=by linarith only [split,div_pos cp wp]
  have cn:c≤n:=by linarith only [gap]
  have np:0<(n:ℝ):=cp.trans_le cn
  have room:c/w≤(n:ℝ)-c:=by linarith only [split]
  have bill: c≤((n:ℝ)-c)*w:=(div_le_iff₀ wp).mp room
  let u:=max (sqrt (n:ℝ)) (n-c)
  have gu:(n:ℝ)-c≤u:=le_max_right ..
  have limit:(n:ℝ)/u≤1+w:=(div_le_iff₀ (gap.trans_le gu)).mpr (by
    have m:=mul_le_mul_of_nonneg_right gu (show 0≤1+w by linarith only [wp])
    nlinarith only [m,bill])
  have deg:=leftLoss np cn
  change c≤(d:ℝ)+516+6144*((n:ℝ)/u) at deg
  have ex:w+(c-(d:ℝ))≤6660+6145*w:=by linarith only [deg,limit]
  have lc:1≤log c:=(le_log_iff_exp_le cp).mpr (by linarith only [cm,exp_one_lt_d9])
  have a0:0≤16384*log c:=by linarith only [lc]
  have S1:1≤S:=by nlinarith only [rich,mul_le_mul_of_nonneg_right lc cp.le,cm]
  have pq:(16384*log c)^c≤S^w:=by
    have z:=rpow_le_rpow (rpow_nonneg a0 _) deep wp.le
    rw [←Real.rpow_mul a0,div_mul_cancel₀ _ wp.ne'] at z
    exact z
  apply (leftTrade p ep prec cm cn nc rich).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ ≤ S^w*S^(c-(d:ℝ)):=mul_le_mul_of_nonneg_right pq (rpow_nonneg (zero_le_one.trans S1) _)
       _ = S^(w+(c-(d:ℝ))):=(rpow_add (zero_lt_one.trans_le S1) ..).symm
       _ ≤ _ := rpow_le_rpow_of_exponent_le S1 ex

end LongTails.Proofs.SeparableLogisticSparseCycle

namespace LongTails.Proofs.SeparableLogisticSparseCycle

noncomputable def width (n c : ℝ) := max (sqrt n) (n-c)
noncomputable def price (n c : ℝ) := n / width n c
open LongTails.Algorithms.SeparableLogisticVirtualFace in
lemma virtualDegree {n c : ℝ} (large:10^10≤n) (lo:n/2≤c) (hi:c≤n) :
    (rank n c:ℝ)≤c+2-price n c/32 := by
  let w:=width n c
  let v:=price n c
  let b:=3*(n-c)+5
  let y:=sqrt (b^2+108*(n-4))
  have np:0<n:=by linarith
  have sq:=sq_sqrt np.le
  have sp:0<sqrt n:=sqrt_pos.mpr np
  have ws:sqrt n≤w:=le_max_left ..
  have wx:n-c≤w:=le_max_right ..
  have w0:0<w:=lt_of_lt_of_le sp ws
  have w5:5≤w:=by
    have five:5≤sqrt n:=by
      apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) sp.le
      nlinarith only [sq,large]
    exact five.trans ws
  have wb:b≤4*w:=by dsimp only [b];linarith only [wx,w5]
  have b0:0≤b:=by dsimp only [b];linarith only [hi]
  have vv:v*w=n:=div_mul_cancel₀ _ w0.ne'
  have vs:v≤sqrt n:=(div_le_iff₀ w0).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left ws sp.le,sq])
  have y2:y^2=b^2+108*(n-4):=sq_sqrt (by nlinarith only [sq_nonneg b,large])
  have y0:0≤y:=sqrt_nonneg _
  have sqw:n≤w^2:=by nlinarith only [sq,pow_le_pow_left₀ sp.le ws 2]
  have yc:y≤15*w:=by
    apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) (by positivity)
    nlinarith only [y2,pow_le_pow_left₀ b0 wb 2,sqw,large]
  have yb:b≤y:=by
    apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) y0
    nlinarith only [y2,large]
  have p:(y-b)*(y+b)=108*(n-4):=by nlinarith only [y2]
  have ge:108*v/32≤y-b:=by
    apply (mul_le_mul_iff_left₀ w0).mp
    have est:=mul_le_mul_of_nonneg_left (show y+b≤19*w by linarith only [yc,wb]) (sub_nonneg.mpr yb)
    nlinarith only [est,p,vv,large]
  have formula:root n c=c+1+(b-y)/108:=rfl
  have zero:0≤c+2-v/32:=by
    have u:sqrt n≤n:=by nlinarith only [sq,sp.le,large,sq_nonneg (sqrt n-1)]
    linarith only [vs,lo,u,large]
  by_cases pos:0≤root n c
  · have floor:=Nat.floor_le pos
    dsimp [rank];push_cast;rw [formula] at floor ⊢;linarith only [floor,ge]
  · have f:⌊root n c⌋₊=0:=Nat.floor_of_nonpos (le_of_not_ge pos)
    dsimp only [rank];rw [f];norm_num
    have u:sqrt n≤n:=by nlinarith only [sq,sp.le,large,sq_nonneg (sqrt n-1)]
    linarith only [vs,lo,u,large]

open LongTails.Algorithms.SeparableLogisticVirtualFace

lemma opposed {n c:ℝ} (large:10^10≤n) (lo:n/2≤c) (hi:c≤n) :
    let d:=min (rank n c) (⌊c-1/(512*n*c)⌋₊-2)
    (d:ℝ)≤c-price n c/64 := by
  intro d
  have np:0<n:=by linarith only [large]
  have cp:0<c:=by linarith only [lo,np]
  let k:=⌊c-1/(512*n*c)⌋₊
  have one:1≤512*n*c:=by nlinarith only [mul_le_mul_of_nonneg_left lo np.le,mul_le_mul_of_nonneg_left large np.le,large]
  have b:1/(512*n*c)≤1:=(div_le_iff₀ (by positivity)).mpr (by linarith only [one])
  have f:2≤k:=Nat.le_floor (by linarith only [b,lo,large])
  have eq:(k-2:ℕ)+2=k:=by omega
  have ec:((k-2:ℕ):ℝ)+2=(k:ℝ):=by exact_mod_cast eq
  have bound:(k:ℝ)≤c:=by
    have u:(k:ℝ)≤c-1/(512*n*c):=Nat.floor_le (by linarith only [b,lo,large])
    linarith only [u,show 0≤1/(512*n*c) by positivity]
  have d1:(d:ℝ)≤((k-2:ℕ):ℝ):=by exact_mod_cast min_le_right (rank n c) (k-2)
  have d2:(d:ℝ)≤(rank n c:ℝ):=by exact_mod_cast min_le_left (rank n c) (k-2)
  have v:=virtualDegree large lo hi
  linarith only [v,d1,d2,ec,bound]

end LongTails.Proofs.SeparableLogisticSparseCycle
