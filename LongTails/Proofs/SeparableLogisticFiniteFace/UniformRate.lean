import LongTails.Proofs.SeparableLogisticFiniteFace.Regimes

open Real OracleTemplate LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs LongTails.Proofs.SeparableLogisticDimer
namespace LongTails.Proofs.SeparableLogisticFiniteFace.UniformRate

private lemma boundedShape {n c s : ℝ} (n5 : 5≤n) (c3 : 3≤c) (c64 : c≤64) (s0 : 0≤s) :
    let u:=min n c
    let A:=log n+min s (u*(1+log (c/u)+log (1+s/u)))
    log (1+n+s)≤4*A ∧ A≤1024*log (1+n+s) := by
  intro u A
  have np : 0<n := by linarith
  have cp : 0<c := by linarith
  have u1 : 1≤u := le_min (by linarith) (by linarith)
  have up := zero_lt_one.trans_le u1
  have un : u≤n := min_le_left ..
  have uc : u≤c := min_le_right ..
  have lp : 1≤log n := (le_log_iff_exp_le np).2 (by linarith only [exp_one_lt_d9,n5])
  have r1 : 1≤c/u := (one_le_div up).2 uc
  have lr := log_nonneg r1
  have lz := log_nonneg (show 1≤1+s/u by have h:=div_nonneg s0 up.le;linarith)
  have lsl := log_le_sub_one_of_pos (show 0<1+s by linarith)
  have su := div_mul_cancel₀ s up.ne'
  have m := log_le_log (show 0<1+s by linarith) (show 1+s≤u*(1+s/u) by nlinarith only [su,u1])
  rw [log_mul up.ne' (by positivity)] at m
  have ull := log_le_log up un
  have base := mul_le_mul_of_nonneg_right u1 (by linarith only [lr,lz]:0≤1+log (c/u)+log (1+s/u))
  have b0 : 0≤min s (u*(1+log (c/u)+log (1+s/u))) := le_min s0 (mul_nonneg up.le (by linarith))
  have sl : log (1+s) ≤ A := by dsimp only [A]; rw [add_min]; apply le_min <;> linarith only [lp,lsl,m,ull,base,lr]
  have nl : log n ≤ A := by dsimp only [A];linarith only [b0]
  have al := log_le_log (by linarith:0<1+n+s) (show 1+n+s ≤ 2*n*(1+s) by nlinarith only [mul_nonneg (show 0≤n-1 by linarith) s0,n5,s0])
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) np.ne'] at al
  have nlow := log_le_log np (show n≤1+n+s by linarith)
  have tlow := log_le_log (by linarith:0<1+s) (show 1+s≤1+n+s by linarith)
  have ru : c/u≤64 := (div_le_iff₀ up).2 (by nlinarith only [c64,u1])
  have rlog := log_le_log (by positivity:0<c/u) ru
  rw [show (64:ℝ)=2^6 by norm_num,log_pow] at rlog
  have sz : s/u ≤ s := div_le_self s0 u1
  have zlog := log_le_log (by positivity:0<1+s/u) (show 1+s/u≤1+s by linarith)
  have uk:=mul_le_mul_of_nonneg_right (uc.trans c64) (by linarith only [lr,lz]:0≤1+log (c/u)+log (1+s/u))
  have sep:=min_le_right s (u*(1+log (c/u)+log (1+s/u)))
  constructor
  · linarith only [al,sl,nl,log_two_lt_d9,lp]
  · dsimp only [A];norm_num only [Nat.cast_ofNat] at rlog
    linarith only [sep,uk,rlog,zlog,lp,nlow,tlow,log_two_lt_d9]

private lemma smallSector {n s X U D : ℝ} (np : 5≤n) (s0 : 0≤s) (d1 : 1≤D) (u0 : 0≤U)
    (xl : n+s≤X) (xu : X≤36*(n+s)) (low : X≤65536*(1+D)) (hi : U≤10^18*X+1) :
    log (1+n+s)≤50000*log (1+D) ∧ log (1+U)≤2000*log (1+n+s) := by
  have b : 0<1+n+s := by linarith
  have dp : 0<1+D := by linarith
  have dlog := log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [d1]:2≤1+D)
  have nlog : 1 ≤ log (1+n+s) := (le_log_iff_exp_le b).2 (by linarith only [np,s0,exp_one_lt_d9])
  have a := log_le_log b (show 1+n+s≤2^17*(1+D) by nlinarith only [low,xl,d1])
  have h := log_le_log (by linarith:0<1+U) (show 1+U≤2^67*(1+n+s) by nlinarith only [xu,hi,np,s0])
  rw [log_mul (by norm_num) dp.ne',log_pow] at a
  rw [log_mul (by norm_num) b.ne',log_pow] at h
  norm_num only [Nat.cast_ofNat] at a h
  exact ⟨by linarith only [a,dlog,log_two_gt_d9],by linarith only [h,nlog,log_two_lt_d9]⟩

private lemma farSector {n c s S U D : ℝ} (n5 : 5≤n) (c64 : c≤64) (s0 : 0≤s) (sl : s≤12*S) (su : S≤60*s)
    (d1 : 1≤D) (old : log n≤18000*log 2+log (2+D))
    (precision : log n<S → S≤8192*(1+D))
    (hi : log (1+U)≤1000+log n+c*log (1+S)) :
    log (1+n+s)≤50000*log (1+D) ∧ log (1+U)≤2000*log (1+n+s) := by
  have np : 0<n := by linarith
  have dp : 0<1+D := by linarith
  have lp : 1≤log (1+n+s) := (le_log_iff_exp_le (by linarith)).2 (by linarith only [n5,s0,exp_one_lt_d9])
  have dlo := log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [d1]:2≤1+D)
  have hD:=log_le_log (by linarith:0<2+D) (show 2+D≤2*(1+D) by linarith)
  rw [log_mul (by norm_num) dp.ne'] at hD
  have old' : log n≤19000*log (1+D) := by linarith only [old,hD,dlo,log_two_gt_d9]
  have nlog:=log_le_log np (show n≤1+n+s by linarith)
  have ls:=log_le_log (show 0<1+S by linarith) (show 1+S≤64*(1+n+s) by linarith only [su,n5,s0])
  rw [log_mul (by norm_num) (by linarith),show (64:ℝ)=2^6 by norm_num,log_pow] at ls
  have mult:=mul_le_mul_of_nonneg_right c64 (log_nonneg (show 1≤1+S by linarith))
  constructor
  · by_cases split : log n<S
    · have paid := precision split
      have cap : 1+s≤2^17*(1+D) := by nlinarith only [paid,sl,d1]
      have t:=log_le_log (by linarith:0<1+s) cap
      rw [log_mul (by norm_num) dp.ne',log_pow] at t
      have h:=log_le_log (by linarith:0<1+n+s) (show 1+n+s≤2*n*(1+s) by nlinarith only [mul_nonneg (show 0≤n-1 by linarith) s0,n5,s0])
      rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) np.ne'] at h
      norm_num only [Nat.cast_ofNat] at t
      linarith only [old',h,t,dlo,log_two_gt_d9]
    · have cap : 1+n+s≤16*n := by linarith only [sl,le_of_not_gt split,log_le_sub_one_of_pos np,n5]
      have t:=log_le_log (by linarith:0<1+n+s) cap
      rw [log_mul (by norm_num) np.ne',show log 16=4*log 2 by rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num] at t
      linarith only [t,old',dlo,log_two_gt_d9]
  · norm_num only [Nat.cast_ofNat] at ls
    linarith only [hi,nlog,ls,mult,lp,log_two_lt_d9]

private lemma rescale {S s n c : ℝ} (sp : 0≤S) (sl : S≤s) (su : s≤12*S) (np : 1≤n) (cp : 1≤c) :
    let u:=min n c
    let A:=fun t => log n+min t (u*(1+log (c/u)+log (1+t/u)))
    A S ≤ A s ∧ A s ≤ 12*A S := by
  intro u A
  have up := zero_lt_one.trans_le (le_min np cp : 1≤u)
  have logn := log_nonneg np
  have logc := log_nonneg ((one_le_div up).2 (min_le_right n c : u≤c))
  have zp := div_nonneg sp up.le
  have z0 := log_nonneg (show 1≤1+S/u by linarith)
  have zl := div_le_div_of_nonneg_right sl up.le
  have lm := log_le_log (by linarith:0<1+S/u) (show 1+S/u≤1+s/u by linarith only [zl])
  have zh := div_le_div_of_nonneg_right su up.le
  rw [mul_div_assoc] at zh
  have ss := sp.trans sl
  have big := log_le_log (by positivity:0<1+s/u) (show 1+s/u ≤ 12*(1+S/u) by linarith only [zh])
  rw [log_mul (by norm_num) (by positivity)] at big
  have aa : 1+log (c/u)+log (1+s/u) ≤ 12*(1+log (c/u)+log (1+S/u)) := by
    linarith only [big,logc,z0,log_le_sub_one_of_pos (by norm_num:0<(12:ℝ))]
  have lu := mul_le_mul_of_nonneg_left aa up.le
  have ll := mul_le_mul_of_nonneg_left lm up.le
  constructor
  · dsimp only [A]
    apply add_le_add_right (min_le_min sl _) _
    linarith only [ll]
  · dsimp only [A]
    rw [mul_add (12:ℝ) (log n),mul_min_of_nonneg _ _ (by norm_num:0≤(12:ℝ))]
    apply add_le_add (by linarith only [logn]) (min_le_min su _)
    linarith only [lu]

private lemma calibrate {n c ε : ℝ} (n5:5≤n) (ep:0<ε) (prec:n^2*ε<1) :
    let C:=2+n^2/((n-2)^2-2)
    let q:=min 1 (max ε (c-C))
    let S:=log (1/(n*ε))/12
    let s:=(12*S)/log (4/q)
    let X:=n+log (2/ε)/log (4/q)
    3≤C ∧ C≤6 ∧ 0≤s ∧ s≤12*S ∧ n+s≤X ∧ X≤36*(n+s) ∧
      (1/10^15≤c-C → S≤60*s) ∧ (64≤c → S≤s) := by
  intro C q S s X
  have np : 0<n:=by linarith
  have den:0<(n-2)^2-2:=by nlinarith only [n5,sq_nonneg (n-5)]
  have bot : 3≤C := by
    dsimp [C]
    have h : 1≤n^2/((n-2)^2-2) := (le_div_iff₀ den).2 (by nlinarith only [n5])
    linarith only [h]
  have top : C≤6 := by
    dsimp [C]
    have h : n^2/((n-2)^2-2) ≤ 4 := (div_le_iff₀ den).2 (by nlinarith only [n5,sq_nonneg (n-5)])
    linarith only [h]
  have qp : 0<q := lt_min zero_lt_one (ep.trans_le (le_max_left ..))
  have qm : q≤1:=min_le_left ..
  have lg := log_le_log (by norm_num:0<(4:ℝ)) ((le_div_iff₀ qp).2 (by linarith only [qm]):4≤4/q)
  have lf : log 4=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  have z1 : 1≤log 4 := by linarith only [lf,log_two_gt_d9]
  have z2 : log 4≤2 := by linarith only [lf,log_two_lt_d9]
  have dp : 0<log (4/q):=by linarith only [z1,lg]
  have logn : log n≤12*S:=by
    have h:n≤1/(n*ε):=(le_div_iff₀ (mul_pos np ep)).2 (by nlinarith only [prec])
    have v:=log_le_log np h
    dsimp [S];linarith only [v]
  have ln:=log_le_log (by norm_num:0<(2:ℝ)) (show 2≤n by linarith only [n5])
  have s0:0≤S:=by linarith only [ln,log_two_gt_d9,logn]
  have eq : log (2/ε)=12*S+log 2+log n := by
    dsimp only [S]
    rw [log_div (by norm_num) ep.ne',one_div,log_inv,log_mul np.ne' ep.ne'];ring
  have sl:0≤s:=div_nonneg (by linarith only [s0]) dp.le
  have su:s≤12*S:=(div_le_iff₀ dp).2 (by nlinarith only [mul_le_mul_of_nonneg_left (z1.trans lg) s0])
  have xl:s*log (4/q)=12*S:=div_mul_cancel₀ _ dp.ne'
  have xq:(X-n)*log (4/q)=log (2/ε):=by dsimp only [X];rw [add_sub_cancel_left,div_mul_cancel₀ _ dp.ne']
  have small:n+s≤X:=by
    suffices h:s≤X-n by linarith only [h]
    apply (mul_le_mul_iff_left₀ dp).mp
    rw [xl,xq]
    nlinarith only [mul_le_mul_of_nonneg_left z2 s0,eq,ln,log_two_gt_d9,s0]
  have large:X≤36*(n+s):=by
    have h:X-n≤36*s:=by
      apply (mul_le_mul_iff_left₀ dp).mp
      rw [xq,mul_assoc,xl]
      nlinarith only [eq,ln,logn,s0]
    linarith only [h,np]
  refine ⟨bot,top,sl,su,small,large,?_,?_⟩
  · intro warm
    have ql:1/10^15≤q:=le_min (by norm_num) (warm.trans (le_max_right ..))
    have rat:4/q≤2^60 := (div_le_iff₀ qp).2 (by norm_num at ql ⊢;linarith only [ql])
    have h:=log_le_log (by positivity:0<4/q) rat
    rw [log_pow] at h;norm_num only [Nat.cast_ofNat] at h
    have cap:log (4/q)≤60:=by linarith only [h,log_two_lt_d9]
    nlinarith only [xl,mul_le_mul_of_nonneg_left cap sl,s0]
  · intro big
    have h:q=1:=min_eq_left (le_trans (by linarith only [big,top]:1≤c-C) (le_max_right ..))
    dsimp only [s];rw [h,div_one]; apply (le_div_iff₀ (by linarith only [z1])).2
    nlinarith only [mul_le_mul_of_nonneg_left z2 s0,s0]

private lemma boundedPrecision (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))(prec:(p.n:ℝ)^2*p.ε<1) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let C:=2+n^2/((n-2)^2-2)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    16/5≤c → c≤64 → 1/10^15≤c-C → log n<S → S≤8192*(1+D) := by
  intro n c S C D cm cu warm high
  have d0:0≤D:=Nat.cast_nonneg _
  by_cases six:6≤c
  · let k:ℕ:=(p.n:ℕ)-2
    have inc:=Pair.accessible p n5 rp gp ep cm cu prec high
    have r:=Pair.termPrice p rp gp ep (k:=k) c rfl cm cu (Pair.geometrySix six
      (by exact_mod_cast (show 3≤k by dsimp only [k];omega)))
    change S≤1000+400*(_ :ℝ) at r
    have h:((SeparableLogisticRepeatedBudget.term p 2 k:ℕ):ℝ)≤D := Nat.cast_le.mpr inc
    linarith only [r,h,d0]
  · let q:=min 1 (c-C)
    have qq:1/10^15≤q:=le_min (by norm_num) warm
    have qp:0<q:=lt_of_lt_of_le (by norm_num) qq
    have q1:q≤1:=min_le_left ..
    have zz:0<log (128/q):=log_pos ((one_lt_div qp).mpr (by linarith only [q1]))
    have rat:128/q≤2^60:=(div_le_iff₀ qp).mpr (by norm_num at qq ⊢;linarith only [qq])
    have h:=log_le_log (by positivity:0<128/q) rat
    rw [log_pow] at h;norm_num only [Nat.cast_ofNat] at h
    have small:log (128/q)≤60:=by linarith only [h,log_two_lt_d9]
    have k:=SeparableLogisticFiniteFace.actual p rp gp ep n5 prec cm (le_of_not_ge six) (by linarith only [warm]:C<c) high
    have paid:S≤128*(1+D)*log (128/q):=(div_le_iff₀ zz).mp k
    nlinarith only [paid,mul_le_mul_of_nonneg_left small (by linarith only [d0]:0≤1+D),d0]

lemma formula (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=2+n^2/((n-2)^2-2)
    let q:=min 1 (max p.ε (c-C))
    let u:=min n c
    let s:=log (1/(n*p.ε))/log (4/q)
    let A:=log n+min s (u*(1+log (c/u)+log (1+s/u)))
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    3≤c → c≤1/sqrt p.ε → A≤2*10^9*log (1+D) ∧ log (1+U)≤8000*A := by
  intro n c C q u s A U D cm horizon
  let S:=log (1/(n*p.ε))/12
  have nn : 5≤n := by dsimp only [n];exact_mod_cast n5
  obtain ⟨cLo,_,s0,sl,xl,xu,warmPrice,largePrice⟩:=calibrate (c:=c) nn ep prec
  let X:=n+log (2/p.ε)/log (4/q)
  have id : 12*(log (1/(n*p.ε))/12)/log (4/q) = s := by dsimp only [s];ring
  change 0 ≤ (12*S)/log (4/q) at s0
  change (12*S)/log (4/q) ≤ 12*S at sl
  change n+(12*S)/log (4/q) ≤ X at xl
  change X ≤ 36*(n+(12*S)/log (4/q)) at xu
  change 1/10^15 ≤ c-C → S ≤ 60*((12*S)/log (4/q)) at warmPrice
  change 64≤c → S ≤ (12*S)/log (4/q) at largePrice
  change (12*S)/log (4/q) = s at id
  rw [id] at s0 sl xl xu warmPrice largePrice
  by_cases large:64≤c
  · have sp : 0≤S := by linarith only [s0,sl]
    have r:=rescale sp (largePrice large) sl (by linarith only [nn]:1≤n) (by linarith only [cm]:1≤c)
    have result:=magnitude p n5 ep rp gp prec large horizon
    have dl : 0≤D:=Nat.cast_nonneg _
    have ld := log_nonneg (show 1≤1+D by linarith)
    change _ ≤ 10^8*log (1+D) ∧ log (1+U) ≤ 64*_ at result
    change _ ≤ A ∧ A ≤ 12*_ at r
    have pu:0≤U:=Nat.cast_nonneg _
    have ln:=log_nonneg (by linarith:1≤1+U)
    exact ⟨by linarith only [result.1,r.2,ld],by linarith only [result.2,r.1,ln]⟩
  have cu:=le_of_not_ge large
  have d1 : 1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec cm
  have d0 : 0≤D:=Nat.cast_nonneg _
  have u0 : 0≤U:=Nat.cast_nonneg _
  have bounds : log (1+n+s)≤50000*log (1+D) ∧ log (1+U)≤2000*log (1+n+s) := by
    by_cases near:c≤16/5 ∨ c-C≤1/10^15
    · have eu:p.ε≤1:=by
        change n^2*p.ε<1 at prec
        nlinarith only [prec,mul_le_mul_of_nonneg_right (show 1≤n^2 by nlinarith only [nn,sq_nonneg (n-5)]) ep.le]
      have cap : max p.ε (c-C) ≤ 1 := by
        apply max_le eu
        change 3≤C at cLo
        rcases near with h|h <;> linarith only [h,cLo]
      have qe : q=max p.ε (c-C) := min_eq_right cap
      apply smallSector nn s0 d1 u0 xl xu
      · dsimp only [X]; rw [qe]
        rcases near with h|h
        · exact (Pair.thresholdWindow p n5 ep prec cm h).2
        · exact (SeparableLogisticFiniteFace.uniformBoundary p rp gp ep n5 prec cm h).1
      · dsimp only [X]; rw [qe]
        rcases near with h|h
        · obtain ⟨hi,_⟩:=Pair.thresholdWindow p n5 ep prec cm h
          change U ≤ 2^33*(n+log (2/p.ε)/log (4/max p.ε (c-C)))+1 at hi
          rw [←qe] at hi
          change U ≤ 2^33*X+1 at hi
          have xp:0≤X:=by linarith only [xl,s0,nn]
          rw [show max p.ε (c-C)=q from qe.symm]
          change U≤10^18*X+1
          linarith only [hi,xp]
        · exact (SeparableLogisticFiniteFace.uniformBoundary p rp gp ep n5 prec cm h).2
    · push Not at near
      exact farSector nn cu s0 sl (warmPrice near.2.le) d1 (Sample.sampleLog ep rp gp cm prec)
        (boundedPrecision p rp gp ep n5 prec near.1.le cu near.2.le)
        (Pair.upperPrice p n5 ep prec (by linarith only [cm]) cu)
  have shape:=boundedShape nn cm cu s0
  change log (1+n+s)≤4*A ∧ A≤1024*log (1+n+s) at shape
  have dl:=log_nonneg (show 1≤1+D by linarith only [d0])
  exact ⟨by linarith only [shape.2,bounds.1,dl],by linarith only [shape.1,bounds.2]⟩

end LongTails.Proofs.SeparableLogisticFiniteFace.UniformRate
