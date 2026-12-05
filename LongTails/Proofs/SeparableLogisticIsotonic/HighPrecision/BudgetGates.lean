import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.UpperEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

structure Geometry (n c ε:ℝ):Prop where
  margin : 128≤c
  samples : 10*c≤n
  pos : 0<ε
  precision : ε*n^2<1
  positive : 0<span n ε
  room : 2^18*c^2≤Real.sqrt (span n ε)

lemma Geometry.facts {n c ε:ℝ} (h:Geometry n c ε) : 0<n ∧ 0<c ∧ 0<ε ∧ 0<span n ε ∧ 2^18*c^2≤span n ε := by
  have cm:=h.margin
  have ns:=h.samples
  have room:=h.room
  have sq:=Real.sq_sqrt h.positive.le
  have one:1≤Real.sqrt (span n ε):=by nlinarith only [room,cm,sq_nonneg (c-1)]
  exact ⟨by linarith,by linarith,h.pos,h.positive,by nlinarith only [room,sq,mul_le_mul_of_nonneg_right one (Real.sqrt_nonneg (span n ε))]⟩

lemma geometricGates {n c ε:ℝ} (h:Geometry n c ε) :
    let H:=1/Real.sqrt ε
    let L:=span n ε
    512≤n ∧ 0<H ∧ n<H ∧ 2*Real.log H≥L ∧ ε≤1/512 ∧
      1/2≤Real.log 2-ε ∧ n*ε≤1 ∧ c<2^76*(1+Real.log H)^3 ∧ n≤Real.log (2/ε)/ε := by
  intro H L
  obtain ⟨np,cp,ep,lp,big⟩:=h.facts
  have sp:=Real.sqrt_pos.mpr ep
  have cm:=h.margin
  have ns:=h.samples
  have nn:512≤n:=by linarith
  have prec:=h.precision
  have hp:0<H:=one_div_pos.mpr sp
  have nh:n<H:=by
    apply (lt_div_iff₀ sp).mpr
    have bad:(n*Real.sqrt ε)^2<1:=by rw [mul_pow,Real.sq_sqrt ep.le];linarith only [prec,mul_comm ε (n^2)]
    nlinarith only [bad,sq_nonneg (n*Real.sqrt ε-1)]
  have LL:L=2*Real.log H-Real.log (2*n):=by
    dsimp only [H,L,span];rw [one_div,Real.log_inv,Real.log_mul (by positivity) ep.ne',
      one_div,Real.log_inv,Real.log_sqrt ep.le];ring
  have l2:0≤Real.log (2*n):=Real.log_nonneg (by linarith)
  have lH:0≤Real.log H:=Real.log_nonneg (by linarith)
  have cL:c≤L:=by nlinarith only [big,cm,sq_nonneg (c-1)]
  have h3: 1+Real.log H≤(1+Real.log H)^3:=by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤1+Real.log H by linarith) (by decide : 1≤3)
  have ne:n*ε≤1:=by nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nn,sq_nonneg (n-1)]) ep.le]
  have e512:ε≤1/512:=by nlinarith only [ne,mul_le_mul_of_nonneg_right nn ep.le]
  have small:1/2≤Real.log 2-ε:=by linarith only [Real.log_two_gt_d9,e512]
  have nle:n≤Real.log (2/ε)/ε:=by
    apply (le_div_iff₀ ep).mpr
    apply ne.trans
    have le:Real.exp 1≤2/ε:=by apply (le_div_iff₀ ep).mpr;nlinarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le ep.le,e512]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) le
  exact ⟨nn,hp,nh,by linarith, e512,small,ne,by linarith only [h3,lH,LL,l2,cL],nle⟩

lemma geometricSample {n c ε g:ℝ} (h:Geometry n c ε) :
    let H:=1/Real.sqrt ε
    let Z:=max n H/(128*Real.log (16*max n H))
    let G:=(max 1 Z)^(min 1 (g*Real.sqrt (Real.log (max 1 Z)))/2^30)
    max n H≤n*G → (unitPrice n c ε)^(level c)≤n/2^42 := by
  intro H Z G practical
  obtain ⟨nn,hp,hn,hL,_,_,_,_,_⟩:=geometricGates h
  obtain ⟨np,cp,ep,lp,big⟩:=h.facts
  let L:=span n ε
  let M:=unitPrice n c ε
  let s:=level c
  let q:=bits c
  have cm:=h.margin
  obtain ⟨s125,sc,_,q6,_,_⟩:=rankFacts cm
  have s1:(1:ℝ)≤s:=by exact_mod_cast (show 1≤s by dsimp only [s];omega)
  have q1:(1:ℝ)≤q:=by exact_mod_cast (show 1≤q by dsimp only [q];omega)
  have mpos:0<M:=div_pos lp (by positivity)
  have ml:M≤L:=by
    have d:1≤2^16*((s:ℝ)+1)*(q:ℝ):=one_le_mul_of_one_le_of_one_le (by linarith only [s1]) q1
    apply (div_le_iff₀ (by positivity : 0<2^16*((s:ℝ)+1)*(q:ℝ))).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left d lp.le
  have hh:max n H=H:=max_eq_right hn.le
  have lh:0≤Real.log H:=Real.log_nonneg (by linarith)
  have scale:1≤128*Real.log (16*H):=by
    have le:=Real.log_le_log (show 0<(2:ℝ) by norm_num) (show 2≤16*H by linarith)
    linarith only [le,Real.log_two_gt_d9]
  have zle:Z≤H:=by dsimp only [Z];rw [hh];exact div_le_self hp.le scale
  have z1:1≤max 1 Z:=le_max_left ..
  have zpos:=zero_lt_one.trans_le z1
  have zlog:Real.log (max 1 Z)≤Real.log H:=Real.log_le_log zpos (max_le (by linarith) zle)
  have price:Real.log G≤Real.log H/2:=by
    dsimp only [G];rw [Real.log_rpow zpos]
    have b:min 1 (g*Real.sqrt (Real.log (max 1 Z)))/2^30≤1/2:=by linarith only [min_le_left (1:ℝ) (g*Real.sqrt (Real.log (max 1 Z)))]
    nlinarith only [mul_le_mul_of_nonneg_right b (Real.log_nonneg z1),zlog]
  have gp:0<G:=Real.rpow_pos_of_pos zpos _
  rw [hh] at practical
  have pr:=Real.log_le_log hp practical
  rw [Real.log_mul np.ne' gp.ne'] at pr
  have logn:L/4≤Real.log n:=by linarith only [pr,price,hL]
  have lg:Real.log L≤8*Real.sqrt (Real.sqrt L):=by
    have z:=Real.sqrt_pos.mpr lp
    have t:=Real.sqrt_pos.mpr z
    have e:=Real.log_le_sub_one_of_pos t
    rw [Real.log_sqrt z.le,Real.log_sqrt lp.le] at e
    linarith only [e,t]
  have room:= h.room
  have rt:=Real.sq_sqrt lp.le
  have tt:=Real.sq_sqrt (Real.sqrt_nonneg L)
  have croot:32*c≤Real.sqrt (Real.sqrt L):=by
    by_contra! bad
    nlinarith only [mul_self_lt_mul_self (Real.sqrt_nonneg _) bad,tt,room,sq_nonneg c,cp]
  have cost:(s:ℝ)*Real.log M≤L/8:=by
    have sm:(s:ℝ)≤c:=by linarith only [sc]
    have a:=mul_le_mul_of_nonneg_left (Real.log_le_log mpos ml) (Nat.cast_nonneg (α:=ℝ) s)
    have b:=mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) s)
    have d:=mul_le_mul_of_nonneg_right (show 32*(s:ℝ)≤Real.sqrt (Real.sqrt L) by linarith only [croot,sm]) (Real.sqrt_nonneg (Real.sqrt L))
    have t1:2≤Real.sqrt L:=by nlinarith only [room,cm,sq_nonneg (c-1)]
    nlinarith only [a,b,d,tt,rt,mul_le_mul_of_nonneg_right t1 (Real.sqrt_nonneg L)]
  apply (Real.log_le_log_iff (pow_pos mpos s) (div_pos np (by positivity))).mp
  rw [Real.log_div np.ne' (by norm_num), Real.log_pow,Real.log_pow]
  push_cast
  nlinarith only [cost,logn,Real.log_two_lt_d9,big,cm,sq_nonneg (c-1)]

lemma Inputs.geometry {n c ε:ℝ} (h:Inputs n c ε) : Geometry n c ε :=
  ⟨h.margin,h.samples,h.pos,h.precision,(accuracy h).2.2.2.1,(bigCosts h.margin (accuracy h).2.2.2.1 h.growing).1⟩

lemma commonGates {n c ε:ℝ} (h:Inputs n c ε) :
    let H:=1/Real.sqrt ε
    let L:=span n ε
    512≤n ∧ 0<H ∧ n<H ∧ 2*Real.log H≥L ∧ ε≤1/512 ∧
      1/2≤Real.log 2-ε ∧ n*ε≤1 ∧ c<2^76*(1+Real.log H)^3 ∧ n≤Real.log (2/ε)/ε := geometricGates h.geometry

lemma sampleDominates {n c ε g:ℝ} (h:Inputs n c ε) :
    let H:=1/Real.sqrt ε
    let Z:=max n H/(128*Real.log (16*max n H))
    let G:=(max 1 Z)^(min 1 (g*Real.sqrt (Real.log (max 1 Z)))/2^30)
    max n H≤n*G → (unitPrice n c ε)^(level c)≤n/2^42 := geometricSample h.geometry

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
