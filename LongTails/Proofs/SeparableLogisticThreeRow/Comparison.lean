import LongTails.Theorems.SeparableLogisticLossGDLowerBound
import LongTails.Theorems.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticThreeRow.Comparison
open LongTails.Setups.SeparableLogisticLossGD
noncomputable section

def P (p:Params):ℝ:=(p.R/p.γ)^2
def H (p:Params):ℝ:=1/Real.sqrt p.ε
def G (p:Params):ℝ:=min 1 (2*(Real.log 2-p.ε))
def D:ℝ:=Real.exp (10^34)
def lower (p:Params):ℕ:=OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
def upper (p:Params):ℕ:=OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)

lemma generalFloor {p:Params} (hn:4≤(p.n:ℕ)) (ep:0<p.ε) (ee:p.ε<Real.log 2):
    ⌊G p*P p*min (P p) (H p)/D⌋₊≤lower p:=by
  have gn:0≤G p:=le_min (by norm_num) (by linarith only [ee])
  have G1:G p≤1:=min_le_left ..
  have cp:0≤P p:=sq_nonneg _
  have hp:0≤H p:=by dsimp [H];positivity
  have den:(2:ℝ)^83≤D:=by
    dsimp [D]
    have eq:Real.log ((2:ℝ)^83)≤(10:ℝ)^34:=by
      rw [Real.log_pow]; norm_num; linarith only [Real.log_two_lt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mp eq
  unfold lower OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  split
  next gh=>
    apply Nat.floor_mono
    let l:=Real.log (1/p.ε)
    let s:=l-2*Real.log (P p)-Real.log l
    have hs:322≤s:=gh.2.2.2
    have hl:16385≤l:=gh.2.2.1
    have bb:1≤min l (256*s):=le_min (by linarith only [hl]) (by linarith only [hs])
    have bound:G p*P p*min (P p) (H p)≤(P p)^2:=calc
      _≤1*P p*min (P p) (H p):=by gcongr
      _≤1*P p*P p:=by gcongr;exact min_le_left ..
      _=_:=by ring
    have bound':(P p)^2≤(P p)^2*min l (256*s):=by simpa using mul_le_mul_of_nonneg_left bb (sq_nonneg _)
    apply (div_le_div_of_nonneg_right (bound.trans bound') (Real.exp_pos _).le).trans
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (zero_le_one.trans bb)) (by norm_num) den
  next _=>rfl

lemma jFloor {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (ee:p.ε<Real.log 2):
    ⌊G p*P p*min (P p) (H p)/D⌋₊≤lower p:=
  generalFloor (by omega) ep ee

set_option maxHeartbeats 700000 in
lemma selected (p:Params):
    let c:=P p
    let h:=H p
    let n:ℝ:=p.n
    let z:=max n h/(128*Real.log (16*max n h))
    let G₀:=(max 1 z)^(min 1 (p.γ/(2*p.R)*Real.sqrt (Real.log (max 1 z)))/2^30)
    let raw:ℕ:=if (p.n:ℕ)=3 ∧ 33/4+1/10^6≤c ∧ 3≤h then 0
      else if c<(if (p.n:ℕ)≤2 then 9 else 2+2/(n-2)) then 1
      else if 4≤(p.n:ℕ) ∧ n≤h ∧ h≤c then ⌈2144*c*h⌉₊
      else if 128*(1+Real.log h)≤n ∧ n≤h ∧ 2^76*(1+Real.log h)^3≤c then ⌈2144*c*h⌉₊
      else if max n h≤n*G₀ then
        128+⌈2^30*(max 0 (c-2)*(Real.log 2-p.ε)*min n
          (max 1 (max 0 (1-2/c)*Real.log (2/p.ε))/p.ε))⌉₊
      else 0
    (p.n:ℕ)=4 → (h≤c ∨ h<n) → (h<n → 1≤G₀) → upper p≤max raw 1:=by
  intro c h n z G₀ raw nx cond big
  have n3:(p.n:ℕ)≠3:=by omega
  have n2:¬(p.n:ℕ)≤2:=by omega
  have n4:4≤(p.n:ℕ):=by omega
  have rawEq:∀R:ℕ,raw≤R→1≤R→ upper p≤R:=by
    intro R limit one
    unfold upper OracleTemplate.SeparableLogisticLossGD.budget
    dsimp only
    apply le_trans (min_le_left ..)
    rw [ite_eq_left n4]
    apply le_trans (min_le_left ..)
    dsimp only [raw] at limit
    simp only [n3,n2,n4,false_and,true_and,ite_false] at limit ⊢
    simp only [←show c=(p.R/p.γ)^2 from rfl,←show h=1/Real.sqrt p.ε from rfl,←show n=(p.n:ℝ) from rfl] at *
    by_cases cheap:c<2+2/(n-2)
    · simp only [cheap,ite_true] at limit ⊢
      repeat' first | exact one | exact le_trans (min_le_left ..) one | split
    by_cases stable:n≤h ∧ h≤c
    · simp only [cheap,stable,true_and,and_true,ite_false,ite_true] at limit ⊢
      repeat' first | exact limit | exact le_trans (min_le_left ..) limit | split
    have hh:h<n:=lt_of_not_ge (fun nh=>stable ⟨nh,cond.resolve_right (not_lt.mpr nh)⟩)
    have easy:max n h≤n*G₀:=by
      rw [max_eq_left hh.le]; have np:0≤n:=by dsimp [n];positivity
      simpa using mul_le_mul_of_nonneg_left (big hh) np
    have weak:¬(128*(1+Real.log h)≤n ∧ n≤h ∧ 2^76*(1+Real.log h)^3≤c):=fun e=>hh.not_ge e.2.1
    dsimp only [G₀,z] at easy limit
    simp only [cheap,stable,weak,easy,ite_false,ite_true] at limit ⊢
    repeat' first | exact limit | exact le_trans (min_le_left ..) limit | split
  exact rawEq _ (le_max_left ..) (le_max_right ..)

def L (p:Params):ℝ:=1+Real.log (2/p.ε)
def next (p:Params):ℕ:=⌈2^20*(P p)^2*((p.n:ℝ)+Real.log (16*P p))*
  (1+Real.log (8192*(p.n:ℝ)*(P p)^3/p.ε))^2⌉₊

lemma bigD:1≤D:=Real.one_le_exp (by norm_num)
lemma afford {p:Params} (ep:0<p.ε) (ee:p.ε<Real.log 2) (hn:(p.n:ℕ)=4):
    G p*P p*min (P p) (H p)≤D*((lower p:ℝ)+1):=by
  have h:=jFloor hn ep ee
  have hi:=Nat.lt_floor_add_one (G p*P p*min (P p) (H p)/D)
  rw [mul_comm D,←div_le_iff₀ (zero_lt_one.trans_le bigD)]
  exact hi.le.trans (add_le_add_left ((Nat.cast_le (α:=ℝ)).mpr h) 1)
lemma priceFacts {p:Params} (ep:0<p.ε) (ee:p.ε<Real.log 2):
    1≤H p ∧ 1≤L p ∧ Real.log 2-p.ε≤G p ∧ 0≤G p ∧ (4≤H p→G p=1):=by
  have e1:p.ε<1:=ee.trans (by linarith only [Real.log_two_lt_d9])
  have sn:0<Real.sqrt p.ε:=Real.sqrt_pos.mpr ep
  have su:Real.sqrt p.ε≤1:=(Real.sqrt_le_left (by norm_num)).mpr (by simpa using e1.le)
  have g0:0≤G p:=le_min (by norm_num) (by linarith only [ee])
  refine ⟨(le_div_iff₀ sn).mpr (by simpa using su),?_,?_,g0,?_⟩
  · dsimp [L]; have lg:=Real.log_nonneg ((le_div_iff₀ ep).mpr (by linarith only [e1]:1*p.ε≤2))
    linarith
  · exact le_min (by linarith only [e1,Real.log_two_lt_d9,ep]) (by linarith only [ee])
  · intro h; dsimp [H] at h
    have ht:Real.sqrt p.ε≤1/4:=by linarith only [(le_div_iff₀ sn).mp h]
    have sq:=pow_le_pow_left₀ sn.le ht 2
    rw [Real.sq_sqrt ep.le] at sq
    exact min_eq_left (by linarith only [sq,Real.log_two_gt_d9])
lemma coarse {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (ee:p.ε<Real.log 2)
    (c1:1≤P p) (gp:0≤p.γ) (rp:0<p.R) (outside:H p≤P p ∨ H p<4):
    (upper p:ℝ)≤2^35*D*((lower p:ℝ)+1):=by
  let c:=P p
  let h:=H p
  let e:=p.ε
  have nr:(p.n:ℝ)=4:=by exact_mod_cast hn
  have cash:=afford ep ee hn
  have facts:=priceFacts ep ee
  have h1:1≤h:=facts.1
  have posc:0<c:=zero_lt_one.trans_le c1
  have positive:0≤Real.log 2-e:=sub_nonneg.mpr ee.le
  have cn:0≤(lower p:ℝ):=by positivity
  let W:=D*((lower p:ℝ)+1)
  have wp:1≤W:=one_le_mul_of_one_le_of_one_le bigD (by linarith)
  have single:1≤min c h:=le_min c1 h1
  have room:c*(Real.log 2-e)≤W:=calc
    _≤G p*c*min c h:=by
      nlinarith only [mul_le_mul_of_nonneg_right facts.2.2.1 posc.le,
        mul_le_mul_of_nonneg_left single (mul_nonneg facts.2.2.2.1 posc.le)]
    _≤_:=cash
  have stable (h4:4≤h) (hc:h≤c):((⌈2144*c*h⌉₊:ℕ):ℝ)≤2^35*W:=by
    have fit:c*h≤W:=by
      change G p*c*min c h≤W at cash
      simpa only [facts.2.2.2.2 h4,one_mul,min_eq_right hc] using cash
    have up:((⌈2144*c*h⌉₊:ℕ):ℝ)≤2144*c*h+1:=(Nat.ceil_lt_add_one (by positivity)).le
    linarith only [fit,up,wp]
  have bound (M:ℝ) (m0:0≤M) (m4:M≤4):((128+⌈2^30*(max 0 (c-2)*(Real.log 2-e)*M)⌉₊:ℕ):ℝ)≤2^35*W:=by
    have cp:max 0 (c-2)≤c:=max_le posc.le (by linarith)
    have qu:=mul_le_mul cp m4 m0 posc.le
    have h':=mul_le_mul_of_nonneg_right qu positive
    have hi:=Nat.ceil_lt_add_one (show 0≤(2:ℝ)^30*(max 0 (c-2)*(Real.log 2-e)*M) by positivity)
    push_cast;linarith only [hi,wp,room,h']
  have low:=selected p hn (by simpa only [nr] using outside) (fun _=>Real.one_le_rpow (le_max_left ..) (div_nonneg (le_min zero_le_one (mul_nonneg (div_nonneg gp (by positivity)) (Real.sqrt_nonneg _))) (by norm_num)))
  rw [nr] at low
  have castBound:=(Nat.cast_le (α:=ℝ)).mpr low
  apply (le_trans castBound ?_).trans_eq (show 2^35*W=2^35*D*((lower p:ℝ)+1) by dsimp [W];ring)
  rw [Nat.cast_max];apply max_le _ (by norm_num;linarith only [wp])
  simp only [hn,show (4:ℕ)≠3 by decide,show ¬(4:ℕ)≤2 by decide,show (4:ℕ)≤4 by decide,false_and,true_and,ite_false]
  split
  · norm_num;linarith only [wp]
  split
  next hx=>exact stable hx.1 hx.2
  split
  next hx=>exfalso; linarith only [hx.1,Real.log_nonneg facts.1]
  split
  · exact bound _ (le_min (by norm_num) (div_nonneg (zero_le_one.trans (le_max_left ..)) ep.le)) (min_le_left ..)
  · norm_num; linarith only [wp]

lemma fine {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (ee:p.ε<Real.log 2)
    (c1:1≤P p) (ch:P p≤H p) (h4:4≤H p):
    (next p:ℝ)≤2^35*D*(L p)^3*((lower p:ℝ)+1):=by
  let c:=P p
  let ell:=L p
  let W:=D*((lower p:ℝ)+1)
  have nr:(p.n:ℝ)=4:=by exact_mod_cast hn
  have cp:0<c:=zero_lt_one.trans_le c1
  have facts:=priceFacts ep ee
  have l1:1≤ell:=facts.2.1
  have wp:1≤W:=one_le_mul_of_one_le_of_one_le bigD (by have n:=Nat.cast_nonneg (α:=ℝ) (lower p);linarith only [n])
  have raw:=afford ep ee hn
  rw [facts.2.2.2.2 h4,one_mul,min_eq_left ch,←sq] at raw
  have c2:c^2≤W:=raw
  have e1:p.ε<1:=ee.trans (by linarith only [Real.log_two_lt_d9])
  have sn:0<Real.sqrt p.ε:=Real.sqrt_pos.mpr ep
  have es:p.ε≤Real.sqrt p.ε:=by
    have u:Real.sqrt p.ε≤1:=(Real.sqrt_le_left (by norm_num)).mpr (by simpa using e1.le)
    nlinarith only [mul_le_of_le_one_right sn.le u,Real.sq_sqrt ep.le]
  have ca:c≤2/p.ε:=ch.trans (by dsimp [H];rw [div_le_div_iff₀ sn ep];linarith only [es,sn])
  have lg:Real.log c≤ell:=by
    have h:=Real.log_le_log cp ca
    change Real.log c≤1+Real.log (2/p.ε);linarith
  have ln2:Real.log 2≤1:=by linarith only [Real.log_two_lt_d9]
  have const4:Real.log 16≤4:=by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num;linarith only [ln2]
  have const15:Real.log 32768≤15:=by
    rw [show (32768:ℝ)=2^15 by norm_num,Real.log_pow]
    norm_num;linarith only [ln2]
  have ec:-Real.log p.ε≤ell:=by
    dsimp only [ell,L];rw [Real.log_div (by norm_num) ep.ne']
    linarith only [Real.log_nonneg (by norm_num:1≤(2:ℝ))]
  have aa:4+Real.log (16*c)≤10*ell:=by
    rw [Real.log_mul (by norm_num) cp.ne'];linarith only [lg,l1,const4]
  let b:=1+Real.log (8192*4*c^3/p.ε)
  have b0:0≤b:=by
    have pow:1≤c^3:=one_le_pow₀ c1
    have h:1≤8192*4*c^3/p.ε:=(le_div_iff₀ ep).mpr (by linarith only [pow,e1])
    dsimp [b];linarith only [Real.log_nonneg h]
  have bb:b≤22*ell:=by
    dsimp [b];rw [show (8192:ℝ)*4=32768 by norm_num,Real.log_div (by positivity) ep.ne',
      Real.log_mul (by norm_num) (pow_pos cp _).ne',Real.log_pow]
    norm_num;linarith only [const15,ec,l1,lg]
  have a0:0≤4+Real.log (16*c):=by
    have h:=Real.log_nonneg (by linarith only [c1] : 1≤16*c)
    linarith
  change ((⌈2^20*(P p)^2*((p.n:ℝ)+Real.log (16*P p))*(1+Real.log (8192*(p.n:ℝ)*(P p)^3/p.ε))^2⌉₊:ℕ):ℝ)≤_
  rw [nr]
  change ((⌈2^20*c^2*(4+Real.log (16*c))*b^2⌉₊:ℕ):ℝ)≤_
  have take:=Nat.ceil_lt_add_one (show 0≤(2:ℝ)^20*c^2*(4+Real.log (16*c))*b^2 by positivity)
  have bound:=mul_le_mul (mul_le_mul c2 aa a0 (zero_le_one.trans wp))
    (pow_le_pow_left₀ b0 bb 2) (sq_nonneg b) (by nlinarith only [mul_nonneg (zero_le_one.trans wp) (zero_le_one.trans l1)] : 0≤W*(10*ell))
  have pay:=one_le_mul_of_one_le_of_one_le wp (one_le_pow₀ (n:=3) l1)
  calc
    _≤2^35*(W*ell^3):=by nlinarith only [take,bound,pay]
    _=_:=by dsimp [W,ell];ring

lemma publicCap {p:Params} (hn:(p.n:ℕ)=4):upper p≤next p:=by
  unfold upper OracleTemplate.SeparableLogisticLossGD.budget
  dsimp only
  apply (min_le_left ..).trans
  rw [ite_eq_left (show 4≤(p.n:ℕ) by omega)]
  apply (min_le_right ..).trans
  unfold next P
  simp only [hn,Nat.sub_self,pow_zero,mul_one]
  rfl

lemma ratio {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (ee:p.ε<Real.log 2)
    (c1:1≤P p) (gp:0≤p.γ) (rp:0<p.R):
    ((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤2^35*Real.exp (10^34)*(1+Real.log (2/p.ε))^3*
      ((OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1):=by
  change (upper p:ℝ)≤_
  by_cases outside:H p≤P p ∨ H p<4
  · have old:=coarse hn ep ee c1 gp rp outside
    have price:=one_le_pow₀ (n:=3) (priceFacts ep ee).2.1
    have pay:=mul_le_mul_of_nonneg_left price (show 0≤2^35*D*((lower p:ℝ)+1) by have d:=bigD;positivity)
    change (upper p:ℝ)≤2^35*D*(L p)^3*((lower p:ℝ)+1)
    nlinarith only [old,pay]
  · push Not at outside
    exact ((Nat.cast_le (α:=ℝ)).mpr (publicCap hn)).trans (fine hn ep ee c1 outside.1.le outside.2)

end
end LongTails.Proofs.SeparableLogisticThreeRow.Comparison
