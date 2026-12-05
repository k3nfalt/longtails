import LongTails.Algorithms.SeparableLogisticThreeRowRate
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LogisticThreeRow.Cost
open LongTails.Algorithms.SeparableLogisticThreeRowRate
noncomputable section
structure Heat (g m n T:ℝ) : Prop where
  theta : 0<dust g m n T
  beta : 0<scale g m (dust g m n T)
  mass : 2≤scale g m (dust g m n T)*m
  initial : 1/(scale g m (dust g m n T)*dust g m n T)<g^2*(n/2)/2
  touch : 1/(scale g m (dust g m n T)*dust g m n T)≤g^2*m/4
  ghost : cap g n*(n*T*dust g m n T)≤g^2*m^2/4
  noise : 128*C g*(2*(n*T*dust g m n T)+1/(g*scale g m (dust g m n T)*dust g m n T))≤mu g m
  small : 128*dust g m n T≤mu g m/C g
  kept : n*dust g m n T≤m/2
  point : cap g n+2*(n*T*dust g m n T)≤3*n/g^2

lemma heat {g m n T:ℝ} (gp:0<g) (gu:g≤1) (mp:0<m) (mu':m≤1) (nl:1≤n) (tl:1≤T):Heat g m n T:=by
  let θ:=dust g m n T
  let B:=scale g m θ
  have np:0<n:=zero_lt_one.trans_le nl
  have tp:0<T:=zero_lt_one.trans_le tl
  have θp:0<θ:=by dsimp [θ,dust];positivity
  have bp:0<B:=by dsimp [B,scale];positivity
  have H:n*T*θ=g^4*m^2/(16384*n):=by dsimp [θ,dust];field_simp
  have hsmall:n*T*θ≤g^3*m/16384:=by
    rw [H];apply (div_le_iff₀ (by positivity)).mpr
    have g4:g^4≤g^3:=by simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg gp.le 3) gu
    have m2:m^2≤m:=by simpa [sq] using mul_le_of_le_one_right mp.le mu'
    have kn:=mul_le_mul g4 m2 (sq_nonneg m) (pow_nonneg gp.le 3)
    have cn:=mul_le_mul_of_nonneg_left nl (show 0≤g^3*m by positivity)
    nlinarith only [kn,cn]
  have ht:n*θ≤n*T*θ:=by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tl np.le) θp.le]
  have θt:θ≤n*T*θ:=(by simpa using mul_le_mul_of_nonneg_right nl θp.le : θ≤n*θ).trans ht
  have g3:g^3≤1:=pow_le_one₀ gp.le gu
  have gm:g^3*m≤m:=(mul_le_of_le_one_left mp.le g3)
  have θu:θ≤1:=by linarith only [θt,hsmall,gm,mu']
  have id:1/(B*θ)=g^4*m/16384:=by dsimp [B,scale];field_simp
  have id2:1/(g*B*θ)=g^3*m/16384:=by dsimp [B,scale];field_simp
  have g42:g^4≤g^2:=by simpa [pow_succ, mul_assoc] using mul_le_of_le_one_right (sq_nonneg g) (pow_le_one₀ gp.le gu (n:=2))
  have warm:g^4*m≤g^2*m:=mul_le_mul_of_nonneg_right g42 mp.le
  refine ⟨θp,bp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2≤B*m
    dsimp [B,scale];rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have g4:=pow_le_one₀ gp.le gu (n:=4)
    have b:=mul_le_of_le_one_right (mul_nonneg (pow_nonneg gp.le 4) mp.le) θu
    nlinarith only [b,mul_le_of_le_one_left mp.le g4,mp]
  · change 1/(B*θ)<_;rw [id]
    have un:=mul_le_mul_of_nonneg_left (mu'.trans nl) (sq_nonneg g)
    nlinarith only [warm,un,mul_pos (sq_pos_of_pos gp) mp]
  · change 1/(B*θ)≤_;rw [id];nlinarith only [warm,mul_nonneg (sq_nonneg g) mp.le]
  · change cap g n*(n*T*θ)≤_
    rw [H];dsimp only [cap];field_simp; nlinarith only [sq_nonneg (g^2*m),mul_nonneg (mul_nonneg (pow_nonneg gp.le 4) (sq_nonneg m)) np.le]
  · change 128*C g*(2*(n*T*θ)+1/(g*B*θ))≤_
    rw [id2];dsimp [C,mu];field_simp
    nlinarith only [hsmall,mul_nonneg (pow_nonneg gp.le 3) mp.le]
  · change 128*θ≤_;dsimp [mu,C];rw [div_div_eq_mul_div];ring_nf at *
    linarith only [θt,hsmall,mul_nonneg (pow_nonneg gp.le 3) mp.le]
  · change n*θ≤_;linarith only [ht,hsmall,gm,mp]
  · change cap g n+2*(n*T*θ)≤_;dsimp only [cap];rw [←sub_nonneg];field_simp
    have Hs:n*T*θ≤1/16384:=by linarith only [hsmall,gm,mu']
    have b:=mul_le_of_le_one_left (show 0≤n*T*θ by positivity) (pow_le_one₀ gp.le gu (n:=2))
    nlinarith only [Hs,b,nl]

end
end LogisticThreeRow.Cost

namespace LogisticThreeRow.Cost
open LongTails.Algorithms.SeparableLogisticThreeRowRate
noncomputable section

structure Counts (g m n T:ℝ) : Prop where
  logOne : 1≤L g m n
  logCap : 1+Real.log (1+2*(cap g n+2*(n*T*dust g m n T))/mu g m)≤L g m n
  bands : C g*(cap g n+2*(n*T*dust g m n T))<(2:ℝ)^(J g m n)*mu g m
  duration : 264*C g*L g m n<(k g m n:ℝ)
  growth : cap g n<(1+g^2/2)^(K g m n)*m
  cover : 2*cap g n+4/g^2*Real.log (cap g n)-
    (2*(n/2)+4/g^2*Real.log (n/2))<(blocks g n:ℝ)

lemma counts {g m n T:ℝ} (gp:0<g) (gu:g≤1) (mp:0<m) (mu':m≤1) (nl:1≤n) (tl:1≤T):
    Counts g m n T:=by
  have np:0<n:=zero_lt_one.trans_le nl
  have ap:0<A g m n:=by dsimp [A];positivity
  have cp:0<C g:=by dsimp [C];positivity
  have up:0<cap g n:=by dsimp [cap];positivity
  have mp':0<mu g m:=by dsimp [mu];positivity
  have two:1≤32*n:=by linarith
  have prod:g^6*m≤1:=(mul_le_of_le_one_left mp.le (pow_le_one₀ gp.le gu)).trans mu'
  have big:1≤A g m n:=(le_div_iff₀ (by positivity:0<g^6*m)).mpr (by linarith only [two,prod])
  have lp:1≤L g m n:=by dsimp [L];linarith only [Real.log_nonneg big]
  have ineq:= (heat gp gu mp mu' nl tl).point
  let U:=cap g n+2*(n*T*dust g m n T)
  have ure:U≤3*n/g^2:=ineq
  have Upos:0<U:=by dsimp [U];have pos:0<dust g m n T:=(heat gp gu mp mu' nl tl).theta;positivity
  have ratio:1+2*U/mu g m≤A g m n:=by
    calc
      _≤1+2*(3*n/g^2)/mu g m:=by gcongr
      _≤A g m n:=by
        dsimp [A,mu];field_simp
        have b:g^6*m≤n:=prod.trans nl
        have c:=mul_le_of_le_one_right np.le (pow_le_one₀ gp.le gu (n:=3))
        nlinarith only [b,c,nl]
  have scalar:C g*U/mu g m≤A g m n:=by
    calc
      _≤C g*(3*n/g^2)/mu g m:=by gcongr
      _≤A g m n:=by dsimp [C,A,mu];field_simp; nlinarith only [mul_le_of_le_one_right np.le gu,np]
  have strict:Real.log (A g m n)<L g m n:=by dsimp [L];linarith
  have jcap:2*L g m n≤(J g m n:ℝ):=Nat.le_ceil _
  have twoLog:(1:ℝ)/2≤Real.log 2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ));norm_num at h ⊢;exact h
  have logJ:Real.log (A g m n)<Real.log ((2:ℝ)^(J g m n)):=by
    rw [Real.log_pow]
    have prod:=mul_le_mul jcap twoLog (by norm_num) (Nat.cast_nonneg _)
    nlinarith only [prod,strict]
  have exponent:0<1+g^2/2:=by positivity
  have logbase:g^2/4≤Real.log (1+g^2/2):=by
    have one:=Real.one_sub_inv_le_log_of_pos exponent
    have delta:g^2/4≤1-(1+g^2/2)⁻¹:=by
      rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ exponent]
      nlinarith only [mul_nonneg (sq_nonneg g) (sub_nonneg.mpr (pow_le_one₀ gp.le gu (n:=2))),sq_nonneg g]
    exact delta.trans one
  have scale:cap g n/m≤A g m n:=by
    dsimp [cap,A];field_simp; nlinarith only [mul_le_of_le_one_right np.le (pow_le_one₀ gp.le gu (n:=4)),np]
  have tick:4*C g*L g m n≤(K g m n:ℝ):=Nat.le_ceil _
  have KL: Real.log (cap g n/m)<Real.log ((1+g^2/2)^(K g m n)):=by
    rw [Real.log_pow]
    have pp:=mul_le_mul tick logbase (by positivity) (Nat.cast_nonneg _)
    have eq:4*C g*L g m n*(g^2/4)=L g m n:=by dsimp [C];field_simp
    rw [eq] at pp
    exact (Real.log_le_log (div_pos up mp) scale).trans_lt (strict.trans_le pp)
  refine ⟨lp,?_,?_,?_,?_,?_⟩
  · exact add_le_add_right (Real.log_le_log (by positivity:0<1+2*U/mu g m) ratio) 1
  · exact (div_lt_iff₀ mp').mp (scalar.trans_lt ((Real.log_lt_log_iff ap (by positivity)).mp logJ))
  · have kn:512*C g*L g m n≤(k g m n:ℝ):=Nat.le_ceil _
    nlinarith only [kn,mul_pos cp (zero_lt_one.trans_le lp)]
  · exact (div_lt_iff₀ mp).mp ((Real.log_lt_log_iff (div_pos up mp) (pow_pos exponent _)).mp KL)
  · have hc:1≤C g:=by dsimp [C];rw [le_div_iff₀ (sq_pos_of_pos gp)];simpa using pow_le_one₀ gp.le gu (n:=2)
    have h4:0≤Real.log (4*C g):=Real.log_nonneg (by linarith)
    have cover:8*C g*(n+Real.log (4*C g))≤(blocks g n:ℝ):=Nat.le_ceil _
    have logdiff:Real.log (cap g n)-Real.log (n/2)=Real.log (4*C g):=by
      rw [←Real.log_div up.ne' (by positivity:0<n/2).ne'];congr 1;dsimp [cap,C];field_simp;norm_num
    have eq:2*cap g n=4*C g*n:=by dsimp [cap,C];ring
    rw [eq]
    change 4*C g*n+4/g^2*Real.log (cap g n)-(2*(n/2)+4/g^2*Real.log (n/2))<_
    have four:4/g^2=4*C g:=by dsimp [C];ring
    rw [four];nlinarith only [congrArg ((4*C g)*·) logdiff,cover,mul_nonneg cp.le h4,mul_pos cp np,np]

end
end LogisticThreeRow.Cost

namespace LogisticThreeRow.Cost
open LongTails.Algorithms.SeparableLogisticThreeRowRate
noncomputable section

lemma display {n:ℕ} {g m:ℝ} (nl:1≤n) (gp:0<g) (gu:g≤1) (mp:0<m) (ml:m≤1):
    steps g m n≤⌈2^16*(C g)^2*((n:ℝ)+Real.log (4*C g))*(L g m n)^2⌉₊*
      (1+⌈4*C g*L g m n⌉₊)^(n-4):=by
  let c:=C g
  let ell:=L g m n
  let a:=(n:ℝ)+Real.log (4*c)
  have c1:1≤c:=by dsimp [c,C];rw [le_div_iff₀ (sq_pos_of_pos gp)]; simpa using pow_le_one₀ gp.le gu (n:=2)
  have l1:1≤ell:=(counts (T:=1) gp gu mp ml (by exact_mod_cast nl) le_rfl).logOne
  have a1:1≤a:=by
    have sz:(1:ℝ)≤n:=by exact_mod_cast nl
    exact sz.trans (le_add_of_nonneg_right (Real.log_nonneg (by linarith only [c1])))
  have posC:0<c:=zero_lt_one.trans_le c1
  have posL:0<ell:=zero_lt_one.trans_le l1
  have posA:0<a:=zero_lt_one.trans_le a1
  have ca:1≤c*a:=one_le_mul_of_one_le_of_one_le c1 a1
  have cl:1≤c*ell:=one_le_mul_of_one_le_of_one_le c1 l1
  have l2:1≤ell^2:=one_le_pow₀ l1
  have cl2:1≤c*ell^2:=one_le_mul_of_one_le_of_one_le c1 l2
  have Cb:(blocks g n:ℝ)≤9*(c*a):=by
    have hi:(blocks g n:ℝ)≤8*c*a+1:=(Nat.ceil_lt_add_one (by positivity:0≤8*c*a)).le
    linarith only [hi,ca]
  have Jb:(J g m n:ℝ)≤3*ell:=by
    have hi:(J g m n:ℝ)≤2*ell+1:=(Nat.ceil_lt_add_one (by positivity:0≤2*ell)).le
    linarith only [hi,l1]
  have kb:(k g m n:ℝ)≤513*(c*ell):=by
    have hi:(k g m n:ℝ)≤512*c*ell+1:=(Nat.ceil_lt_add_one (by positivity:0≤512*c*ell)).le
    linarith only [hi,cl]
  have leafCap:(leaf g m n:ℝ)≤4096*(c*ell^2):=by
    unfold leaf;push_cast
    have prod:=mul_le_mul Jb kb (Nat.cast_nonneg _) (by positivity)
    nlinarith only [prod,cl2]
  have mult:=mul_le_mul Cb leafCap (Nat.cast_nonneg _) (by positivity)
  have factor:1+blocks g n*leaf g m n≤⌈2^16*(C g)^2*((n:ℝ)+Real.log (4*C g))*(L g m n)^2⌉₊:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply LE.le.trans _ (Nat.le_ceil _)
    change 1+(blocks g n:ℝ)*(leaf g m n:ℝ)≤2^16*c^2*a*ell^2
    have prod:=one_le_mul_of_one_le_of_one_le ca cl2
    nlinarith only [prod,mult]
  let D:=(K g m n+1)^(n-4)
  have ok:0<D:=Nat.pow_pos (by omega)
  change 1+blocks g n*((K g m n+1)^(n-4)*leaf g m n)≤_*(1+K g m n)^(n-4)
  rw [Nat.add_comm 1 (K g m n)]
  calc
    _≤(1+blocks g n*leaf g m n)*D:=by
      rw [Nat.add_mul,one_mul];dsimp only [D];rw [Nat.mul_right_comm (blocks g n) (leaf g m n)]
      rw [Nat.mul_assoc]; exact Nat.add_le_add_right ok _
    _≤_:=Nat.mul_le_mul_right D factor

end
end LogisticThreeRow.Cost
